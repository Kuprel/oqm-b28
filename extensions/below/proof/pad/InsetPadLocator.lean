import InsetHubValues

/-!
# Consecutive coordinate projections

A location identifies a rectangular selector by its numbers in two
frames. Padding whole packed rows then implements the projection or
its transpose exactly, also for products with a direction index.
-/
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1450000
namespace Theory.KitaevCut.Inset.Machine.Iron
open Matrix Board Finset
noncomputable section
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {p : Frame I} {q : Frame J} {v : Frame K} {R : Matrix I J ℝ} {k : ℕ}

structure Loc (p : Frame I) (q : Frame J) (k : ℕ) (R : Matrix I J ℝ) : Prop where
  room : k+p.n ≤ q.n
  entry : ∀ i j, R i j = if q.val j = k+p.val i then 1 else 0

theorem Frame.covers (p : Frame I) (i : ℕ) (hi : i < p.n) : ∃ a, p.val a = i := by
  let g : I → Fin p.n := fun j => ⟨p.val j,p.bound j⟩
  have hg : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨fun _ _ h => p.inj (congrArg Fin.val h),by rw [Fintype.card_fin,p.card]⟩
  obtain ⟨a,ha⟩ := hg.surjective ⟨i,hi⟩
  exact ⟨a,congrArg Fin.val ha⟩

omit [Fintype K] in
theorem Loc.hit (h : Loc p q k R) (X : Matrix K I ℝ) (i : I) (j : J)
    (hj : q.val j = k+p.val i) (w : K) : (X*R) w j = X w i := by
  classical
  simp [Matrix.mul_apply,h.entry,hj,p.inj.eq_iff]

omit [Fintype K] in
theorem Loc.miss (h : Loc p q k R) (X : Matrix K I ℝ) (j : J)
    (hj : ¬(k ≤ q.val j ∧ q.val j < k+p.n)) (w : K) : (X*R) w j = 0 := by
  have ha (i : I) : q.val j ≠ k+p.val i := by have := p.bound i; omega
  simp [Matrix.mul_apply,h.entry,ha]

omit [Fintype K] in
theorem Loc.at_hit (h : Loc p q k R) (X : Matrix I K ℝ) (i : I) (j : J)
    (hj : q.val j = k+p.val i) (w : K) : (Rᵀ*X) j w = X i w := by
  classical
  simp [Matrix.mul_apply,transpose_apply,h.entry,hj,p.inj.eq_iff]

omit [Fintype K] in
theorem Loc.at_miss (h : Loc p q k R) (X : Matrix I K ℝ) (j : J)
    (hj : ¬(k ≤ q.val j ∧ q.val j < k+p.n)) (w : K) : (Rᵀ*X) j w = 0 := by
  have ha (i : I) : q.val j ≠ k+p.val i := by have := p.bound i; omega
  simp [Matrix.mul_apply,transpose_apply,h.entry,ha]

end
namespace Board

def colsPad (k n : ℕ) (A : Board) : Board where
  cell i j := if k ≤ j ∧ j < k+n then A.cell i (j-k) else 0
  row i := A.row i * (radix:ℤ)^k
  cap := A.cap

def rowsPad (k m : ℕ) (A : Board) : Board where
  cell i j := if k ≤ i ∧ i < k+m then A.cell (i-k) j else 0
  row i := if k ≤ i ∧ i < k+m then A.row (i-k) else 0
  cap := A.cap

variable {A : Board} {k m n r : ℕ}

theorem Fits.cols_pad (ha : Fits m n A) (hk : k+n ≤ r) : Fits m r (colsPad k n A) := by
  refine ⟨fun i hi => ?_,fun i hi j _ => ?_⟩
  · simp only [colsPad,ha.packed i hi,pack_block _ hk]
  · simp only [colsPad]
    split
    · exact ha.limit i hi _ (by omega)
    · simp

theorem Fits.rows_pad (ha : Fits m n A) (k r : ℕ) : Fits r n (rowsPad k m A) := by
  refine ⟨fun i _ => ?_,fun i _ j hj => ?_⟩
  · by_cases h : k ≤ i ∧ i < k+m
    · simp only [rowsPad,ite_eq_left h]
      exact ha.packed _ (by omega)
    · simp only [rowsPad,ite_eq_right h]
      exact (Fits.zero_fit 1 n).packed 0 (by decide)
  · simp only [rowsPad]
    split
    · exact ha.limit _ (by omega) j hj
    · simp

end Board
end Theory.KitaevCut.Inset.Machine.Iron
