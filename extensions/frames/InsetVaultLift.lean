import InsetVaultGrade
import InsetVaultTest

/-!
# From the short lists to a boundary multiplier

Each nonzero coefficient of a congruence has a witness in its source
with the same pair of grades. This argument works for rectangular
basis maps and for either tensor of the multiplier.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Theory.KitaevCut.Inset.Ends.Project
open Matrix Galerkin Transfer Finset
open scoped Kronecker
noncomputable section

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  {m : Model I J} {k : Model X Y}
  {P : Matrix I X ℝ} {N : Matrix J Y ℝ}

omit [Fintype I] in
theorem sym (P : Matrix I X ℝ) {K : Matrix X X ℝ} (h : Kᵀ=K) :
    (P*K*Pᵀ)ᵀ = P*K*Pᵀ := by
  rw [transpose_mul,transpose_transpose,transpose_mul,h,Matrix.mul_assoc]

theorem Expansion.tensor (e : Expansion m k P N) :
    tensors m.Y m.data.base =
      (P ⊗ₖ N) * tensors k.Y k.data.base * (P ⊗ₖ N)ᵀ := by
  rw [e.first,e.second,trans_tensor]
  change (P*k.Y*Pᵀ) ⊗ₖ (N*k.data.base*Nᵀ) =
    (P ⊗ₖ N) * (k.Y ⊗ₖ k.data.base) * (Pᵀ ⊗ₖ Nᵀ)
  rw [Matrix.mul_kronecker_mul,Matrix.mul_kronecker_mul]

theorem Expansion.support (e : Expansion m k P N) {C : Joint X Y} {x y : I × J}
    (a : ((P ⊗ₖ N) * C * (P ⊗ₖ N)ᵀ) x y ≠ 0) :
    ∃ i j, C i j ≠ 0 ∧ m.data.a.tag x.1 = k.data.a.tag i.1 ∧
      m.data.b.tag x.2 = k.data.b.tag i.2 ∧ m.data.a.tag y.1 = k.data.a.tag j.1 ∧
      m.data.b.tag y.2 = k.data.b.tag j.2 := by
  by_contra! h
  apply a
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro j _
  rw [Matrix.mul_apply,Finset.sum_mul]
  apply sum_eq_zero
  intro i _
  change P x.1 i.1 * N x.2 i.2 * C i j * (P y.1 j.1 * N y.2 j.2) = 0
  by_cases p : P x.1 i.1 = 0
  · simp [p]
  by_cases q : N x.2 i.2 = 0
  · simp [q]
  by_cases a : P y.1 j.1 = 0
  · simp [a]
  by_cases b : N y.2 j.2 = 0
  · simp [b]
  by_cases c : C i j = 0
  · simp [c]
  exact (h i j c (e.left.tag _ _ p) (e.right.tag _ _ q)
    (e.left.tag _ _ a) (e.right.tag _ _ b)).elim

theorem Expansion.off (e : Expansion m k P N) {C : Joint X Y}
    (a : switch k.data.a.tag k.data.b.tag C) :
    switch m.data.a.tag m.data.b.tag ((P ⊗ₖ N) * C * (P ⊗ₖ N)ᵀ) := by
  intro x y z
  obtain ⟨i,j,h,r,s,t,u⟩ := e.support z
  rw [r,s,t,u]
  exact a i j h

theorem Expansion.signs (e : Expansion m k P N)
    (a : opposite k.data.a.tag (tensors k.Y k.data.base)) :
    opposite m.data.a.tag (tensors m.Y m.data.base) := by
  rw [e.tensor]
  intro x y z
  obtain ⟨i,j,h,r,s,t,u⟩ := e.support z
  rw [r,t]
  exact a i j h

variable [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]

structure Quality (m : Model I J) (lo hi : ℝ) : Prop where
  below : Stores (m.data.b.side false) (m.data.base - lo • unitForm m.data.b.read)
  above : Stores (m.data.b.side false) (hi • unitForm m.data.b.read - m.data.base)
  first : m.Yᵀ = m.Y
  second : m.data.baseᵀ = m.data.base
  corr : m.correctionᵀ = m.correction
  odd : switch m.data.a.tag m.data.b.tag (tensors m.Y m.data.base)
  off : switch m.data.a.tag m.data.b.tag m.correction
  signs : opposite m.data.a.tag (tensors m.Y m.data.base)

variable {lo hi : ℝ}

omit [DecidableEq I] [DecidableEq X] in
theorem Expansion.quality (e : Expansion m k P N) (h : k.data.b.read * Nᵀ = m.data.b.read)
    (q : Quality k lo hi) : Quality m lo hi := by
  have hp : m.data.base = pull Nᵀ k.data.base := by rw [pull,transpose_transpose,e.second]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,e.signs q.signs⟩
  · rw [hp]
    exact e.right.below h lo q.below
  · rw [hp]
    exact e.right.above h hi q.above
  · rw [e.first]
    exact sym P q.first
  · rw [e.second]
    exact sym N q.second
  · rw [e.joint]
    exact sym _ q.corr
  · rw [e.tensor]
    exact e.off q.odd
  · rw [e.joint]
    exact e.off q.off

end
end Theory.KitaevCut.Inset.Ends.Project
