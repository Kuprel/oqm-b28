import CubicEdge

/-!
# Three-factor Hölder from Cauchy–Schwarz
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Cubic
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Boundary Susceptibility Amplified
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {ι : Type} [Fintype ι] {X Y Z W : ι → ℝ}

theorem root_bound (hx : 0 ≤ X) (hy : 0 ≤ Y) (hw : 0 ≤ W)
    (h : ∀ i, W i ^ 2 = X i * Y i) :
    (∑ i, W i)^2 ≤ (∑ i, X i)*(∑ i, Y i) := by
  have f := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (X i)) (fun i => Real.sqrt (Y i))
  have e (i : ι) : Real.sqrt (X i) * Real.sqrt (Y i) = W i := by
    rw [← Real.sqrt_mul (hx i),← h i,Real.sqrt_sq (hw i)]
  simpa only [e,Real.sq_sqrt (hx _),Real.sq_sqrt (hy _)] using f

theorem fourth_bound (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hw : 0 ≤ W)
    (h : ∀ i, W i ^ 3 = X i * Y i * Z i) :
    (∑ i, W i)^4 ≤ (∑ i, X i)*(∑ i, Y i)*((∑ i, Z i)*(∑ i, W i)) := by
  let A := fun i => Real.sqrt (X i * Y i)
  let B := fun i => Real.sqrt (Z i * W i)
  have a : 0 ≤ A := fun _ => Real.sqrt_nonneg _
  have b : 0 ≤ B := fun _ => Real.sqrt_nonneg _
  have c := root_bound hx hy a (fun i => Real.sq_sqrt (mul_nonneg (hx i) (hy i)))
  have d := root_bound hz hw b (fun i => Real.sq_sqrt (mul_nonneg (hz i) (hw i)))
  have r (i : ι) : W i ^ 2 = A i * B i := by
    unfold A B
    rw [← Real.sqrt_mul (mul_nonneg (hx i) (hy i)),← mul_assoc,← h i,
      show W i ^ 3 * W i = (W i ^ 2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  rw [show 4 = 2*2 by rfl,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) (root_bound a b hw r) 2).trans
  rw [mul_pow]
  exact mul_le_mul c d (sq_nonneg _) ((sq_nonneg _).trans c)

theorem triple (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hw : 0 ≤ W)
    (h : ∀ i, W i ^ 3 = X i * Y i * Z i) :
    (∑ i, W i)^3 ≤ (∑ i, X i)*(∑ i, Y i)*(∑ i, Z i) := by
  rcases (Finset.sum_nonneg (s := Finset.univ) (fun i _ => hw i)).eq_or_lt with e|e
  · rw [← e,zero_pow (by decide)]
    exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => hx i)
      (Finset.sum_nonneg fun i _ => hy i)) (Finset.sum_nonneg fun i _ => hz i)
  apply (mul_le_mul_iff_left₀ e).mp
  rw [mul_assoc ((∑ i, X i) * _),← pow_succ]
  exact fourth_bound hx hy hz hw h

end
end Theory.KitaevCut.Cubic
