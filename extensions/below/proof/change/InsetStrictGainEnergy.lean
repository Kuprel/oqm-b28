import InsetStrictGainForms

/-!
# The gain inequality and the storage on the initial subspace
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Finset Matrix
open Guard (Rows)
noncomputable section

variable {d n : ℕ} {D : Data} {f U : C (n+2)} {A B : Update n}

theorem subtract_value (G J : H d) (x : C d) :
    Defect.value (G-J) x x = Defect.value G x x - Defect.value J x x := by
  simp only [Defect.value,Matrix.sub_apply,_root_.mul_sub,_root_.sub_mul,sum_sub_distrib]

theorem Certified.clear_cost (h : Certified d n D) (x : C d) : 0 ≤ cost D.current x := by
  have he (i j : Fin d) : |(gramAt d D.clear - formAt d D.current) i j +
      (if i = j then (1:ℝ)/2^40 else 0)| ≤ 1/2^51 := by
    rw [Matrix.sub_apply,← abs_neg,neg_add_rev,neg_sub]
    convert h.bottom i j using 2
    ring
  have hd : (Fintype.card (Fin d):ℝ) * (1/2^51) ≤ 1/2^40 := by
    have hd : (d:ℝ) ≤ (2:ℝ)^11 := by
      exact_mod_cast (show d ≤ 2^11 by have := h.enough;have := h.small;omega)
    rw [Fintype.card_fin]
    linarith
  have hc := Defect.shifted he hd x
  rw [subtract_value] at hc
  exact (gram_nonneg _ _).trans (sub_nonpos.mp hc)

def drift (n : ℕ) (D : Data) (U f : C (n+2)) (A B : Update n) : H (n+2) :=
  Matrix.of fun i j =>
    - (U i*U j - f i*f j - gramAt (n+2) D.factor i j -
    Defect.value (formAt n D.start) (A i) (A j) + liftAt n D.current i j -
    Defect.value (formAt n D.stop) (B i) (B j))

theorem drift_value (x : C (n+2)) :
    Defect.value (drift n D U f A B) x x =
      - ((signal U x)^2 - (signal f x)^2 - Defect.value (gramAt (n+2) D.factor) x x -
          cost D.start (update A x) + cost D.current (fun i : Fin n => x (Fin.castAdd 2 i)) -
          cost D.stop (update B x)) := by
  rw [← lift_value,← value_update,← value_update,← pair_value,← pair_value]
  simp only [Defect.value,drift,Matrix.of_apply,_root_.mul_add,_root_.add_mul,
    _root_.mul_sub,_root_.sub_mul,_root_.mul_neg,_root_.neg_mul,sum_sub_distrib,sum_add_distrib,
    Finset.sum_neg_distrib]

theorem Certified.step (h : Certified d n D) (hc : Fits n D U f A B) (x : C (n+2)) :
    (signal f x)^2 + cost D.start (update A x) + cost D.stop (update B x) -
      cost D.current (fun i : Fin n => x (Fin.castAdd 2 i)) ≤ (signal U x)^2 := by
  have he (i j : Input n) : |drift n D U f A B i j +
      (if i = j then (1:ℝ)/2^49 else 0)| ≤ 1/2^60 := by
    rw [drift,Matrix.of_apply,← abs_neg]
    have h₀ := h.error hc i j
    unfold StrictGain.noise at h₀
    convert h₀ using 2
    ring
  have hd : (Fintype.card (Input n):ℝ) * (1/2^60) ≤ 1/2^49 := by
    have hn : (Fintype.card (Input n):ℝ) ≤ (2:ℝ)^11 := by
      exact_mod_cast (show Fintype.card (Input n) ≤ 2^11 by simpa [Input] using h.small)
    linarith
  have hr := Defect.shifted he hd x
  rw [drift_value] at hr
  linarith only [hr,gram_nonneg D.factor x]

end
end Theory.KitaevCut.Inset.Machine.StrictGain
