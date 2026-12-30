import InsetStrictGainLayout

/-!
# Extending the quadratic cost by zero and by a signal
-/
set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Finset Guard
noncomputable section

variable {d n : ℕ} {D : Data}

theorem cost_scale (S : Rows) (x : C n) (r : ℝ) :
    cost S (r • x) = r^2 * cost S x := by
  simp only [cost,Defect.value,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem cost_extend (S : Rows) (x : C n) : cost S (extend x 0) = cost S x := by
  simp [cost,Defect.value,Fin.sum_univ_castSucc,extend_last,extend_old,formAt,Matrix.of_apply,
    reading]

theorem extend_zero (d : ℕ) : extend (0 : C d) 0 = 0 := by
  ext i
  exact Fin.lastCases (extend_last _ _) (fun _ => extend_old _ _ _) i

theorem Certified.first (h : Certified d (n+1) D) (s : ℝ) :
    cost D.start (extend (0 : C n) s) ≤ 0 := by
  simp [cost,Defect.value,Fin.sum_univ_castSucc,extend_last,extend_old,formAt,Matrix.of_apply,
    reading,Fin.val_last]
  have t : cell (D.start n) n < 0 := by simpa using h.vectors.2.2
  have h₁ : real (cell (D.start n) n) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    exact_mod_cast t.le
  calc
    _ = real (cell (D.start n) n) * s^2 := by ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h₁ (sq_nonneg _)

theorem uniform_scale (r : ℝ) (v : C n) (b : ℝ) :
    r • extend v b = extend (r • v) (r*b) := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp only [Pi.smul_apply,smul_eq_mul,extend_last,extend_old]

theorem pair_same {x y : C n} {a b c d : ℝ} (h : x = y)
    (h₁ : a = c) (h₂ : b = d) : pair x a b = pair y c d := by rw [h,h₁,h₂]

theorem extend_eq {x y : C (n+1)} (h : ∀ i, x (Fin.castSucc i) = y (Fin.castSucc i))
    (h' : x (Fin.last n) = y (Fin.last n)) : x = y := by
  ext i
  exact Fin.lastCases h' h i

end
end Theory.KitaevCut.Inset.Machine.StrictGain
