import Kitaev.Cut.Criterion

/-!
# A negative signed ground value forces a zero as the first pin is released
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Theory.KitaevCut.Unpin
open Matrix Set
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B X Y : Matrix ι ι ℝ} {e t s : ℝ}

def path (B X : Matrix ι ι ℝ) (t : ℝ) := B+t • X

theorem path_sym (h : Site e B X Y) (t : ℝ) : (path B X t)ᵀ = path B X t := by
  rw [path,transpose_add,transpose_smul,h.dsym,h.tsym]

theorem path_square (h : Site e B X Y) (t : ℝ) :
    path B X t * path B X t =
      B*B + t • ((2:ℝ) • (e • (1 : Matrix ι ι ℝ) - Y)) + t^2 • (1 : Matrix ι ι ℝ) := by
  rw [path,add_mul,mul_add,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    mul_smul_comm,h.tsq,← h.anti]
  module

theorem path_le (h : Site e B X Y) (ht : 0 ≤ t) (i j : ι) (hne : i ≠ j) :
    (path B X t * path B X t) i j ≤ (B*B) i j := by
  rw [path_square h]
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
    one_apply_ne hne,mul_zero,zero_sub,add_zero]
  linarith [mul_nonneg ht (h.jpos i j)]

theorem path_neg (h : Site e B X Y) (ht : 0 ≤ t) :
    Neg (path B X t * path B X t) :=
  fun i j hne => (path_le h ht i j hne).trans (h.neg _ _ hne)

theorem path_conn (h : Site e B X Y) (ht : 0 ≤ t) :
    Conn (path B X t * path B X t) := by
  intro S hS hc
  apply h.conn S hS
  intro i hi j hz
  by_cases he : i = j
  · exact he ▸ hi
  · exact hc i hi j (lt_of_le_of_lt (path_le h ht i j he) ((h.neg _ _ he).lt_of_ne hz)).ne

theorem end_pos (h : Site e B X Y) (he : 0 < e) {u : ι → ℝ}
    (hu : Good (path B X 1) u s) : 0 < s := by
  have hrel : path B X 1 * X + X * path B X 1 =
      (2:ℝ) • (e • (1 : Matrix ι ι ℝ) - Y) + (2:ℝ) • (1 : Matrix ι ι ℝ) := by
    rw [path,one_smul,add_mul,mul_add,h.tsq,← h.anti]
    module
  have hp : 0 ≤ u ⬝ᵥ (X *ᵥ u) := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hu.nonneg i) (Finset.sum_nonneg (fun j _ => mul_nonneg
      (h.tpos i j) (hu.nonneg j)))
  have v := congrArg (fun Z => u ⬝ᵥ (Z *ᵥ u)) hrel
  simp only [add_mulVec,← mulVec_mulVec,dotProduct_add,symm_dot (path_sym h 1),
    hu.eig,smul_dotProduct,mulVec_smul,dotProduct_smul,smul_eq_mul,smul_mulVec,sub_mulVec,
    one_mulVec,dotProduct_sub,hu.unit] at v
  by_contra! hn
  linarith [mul_nonpos_of_nonpos_of_nonneg hn hp,h.jle u,hu.unit]

theorem crossing [Nonempty ι] (h : Site e B X Y) (he : 0 < e)
    (h0 : ∃ u s, Good B u s ∧ s < 0) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∃ u, Good (path B X t) u 0 := by
  have uniq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (u : ι → ℝ) (s : ℝ) (v : ι → ℝ) (r : ℝ)
      (hu : Good (path B X t) u s) (hv : Good (path B X t) v r) : s = r :=
    eig_unique (path_sym h t) (hu.pos (path_neg h ht.1) (path_conn h ht.1))
      hv.nonneg hv.ne hu.eig hv.eig
  have hz : ∃ u s, Good (path B X 0) u s ∧ s < 0 := by simpa [path] using h0
  by_contra hno
  have nz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (u : ι → ℝ) (s : ℝ)
      (hu : Good (path B X t) u s) : s ≠ 0 := by
    rintro rfl
    rcases ht.1.eq_or_lt with ht0|ht0
    · subst t
      obtain ⟨v,r,hv,hr⟩ := hz
      exact hr.ne (uniq 0 ht v r u 0 hv hu)
    rcases ht.2.eq_or_lt with ht1|ht1
    · subst t
      exact lt_irrefl _ (end_pos h he hu)
    exact hno ⟨t,⟨ht0,ht1⟩,u,hu⟩
  have hc : Continuous (path B X) := by unfold path;fun_prop
  obtain ⟨u,s,hu,hs⟩ := sign_path hc (fun t ht => exists_good (path_sym h t)
    (path_neg h ht.1) (path_conn h ht.1)) uniq nz hz
  exact hs.not_gt (end_pos h he hu)

end
end Theory.KitaevCut.Unpin
