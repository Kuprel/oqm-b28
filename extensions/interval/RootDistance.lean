import Kitaev.Cut.Roots

/-! A uniform lower bound at one parameter excludes nearby determinant roots
at a given size. The radius is proportional to the inverse square root of
the number of terms in the linear part of the charge. -/
set_option autoImplicit false
namespace Theory.KitaevCut
open Matrix

variable {a b k : ℝ} {n : ℕ}

/-- The change in the signed charge is a scaled isometry. -/
theorem charge_difference (ha : 0 < a) (hb : 0 < b) :
    ∀ n (v : Cube n → ℝ),
      q (D a n - D b n) v = ((n:ℝ)+1) * (a-b)^2 * (v ⬝ᵥ v)
  | 0, v => by
    rw [q, D, D]
    simp only [sub_mulVec, smul_mulVec, one_mulVec, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, Nat.cast_zero]
    ring
  | n+1, v => by
    let x : Cube n → ℝ := v ∘ Sum.inl
    let y : Cube n → ℝ := v ∘ Sum.inr
    let H := D a n - D b n
    have sym : Hᵀ = H := by
      rw [show H = D a n - D b n by rfl, transpose_sub, (site ha n).dsym, (site hb n).dsym]
    have form : D a (n+1) - D b (n+1) =
        fromBlocks H ((a-b) • 1) ((a-b) • 1) (-H) := by
      change P a 1 (D a n) (T n) - P b 1 (D b n) (T n) = _
      unfold P H
      ext (i|i) (j|j) <;> simp [sub_mul]
      ring
    rw [form]
    let w : Cube n ⊕ Cube n → ℝ := v
    change q (fromBlocks H ((a-b) • 1) ((a-b) • 1) (-H)) w = _ * (w ⬝ᵥ w)
    rw [q, fromBlocks_mulVec, dot_sum, dot_sum w w]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, smul_mulVec, one_mulVec, neg_mulVec]
    have hx : q H x = ((n:ℝ)+1)*(a-b)^2 * (x ⬝ᵥ x) := charge_difference ha hb n x
    have hy : q H y = ((n:ℝ)+1)*(a-b)^2 * (y ⬝ᵥ y) := charge_difference ha hb n y
    unfold q at hx hy
    change (H *ᵥ x + (a-b) • y) ⬝ᵥ (H *ᵥ x + (a-b) • y) +
      ((a-b) • x + -(H *ᵥ y)) ⬝ᵥ ((a-b) • x + -(H *ᵥ y)) =
      _ * (x ⬝ᵥ x + y ⬝ᵥ y)
    simp only [add_dotProduct, dotProduct_add, neg_dotProduct, dotProduct_neg, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, Nat.cast_succ, hx, hy, dotProduct_comm y (H *ᵥ x),
      dotProduct_comm (H *ᵥ y) x]
    have cross := symm_dot sym x y
    linarith only [congrArg (fun t : ℝ => (a-b)*t) cross]

/-- Any determinant root has an explicit distance from a certified point. -/
theorem root_distance (ha : 0 < a) (hb : 0 < b)
    (h : ∀ v : Cube n → ℝ, k * (v ⬝ᵥ v) ≤ q (D a n) v)
    (hr : (D b n).det = 0) : k ≤ ((n:ℝ)+1) * (b-a)^2 := by
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hr
  have pos := (dot_self_nonneg v).lt_of_ne (fun eq => hv (dot_self_eq_zero' eq.symm))
  have eq := charge_difference ha hb n v
  rw [q, sub_mulVec, he, sub_zero, sub_sq_comm] at eq
  exact le_of_mul_le_mul_right ((h v).trans_eq eq) pos

end Theory.KitaevCut
