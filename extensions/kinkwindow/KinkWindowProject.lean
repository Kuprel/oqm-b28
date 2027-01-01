import ReflectCutHalf

/-!
# Dropping one coordinate in a window of the cut
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkWindow
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}

theorem avg_lo (x : V (n+2)) : lo (avg (n+1) x) = avg n (lo x) := rfl

theorem avg_hi (x : V (n+2)) : hi (avg (n+1) x) = avg n (hi x) := rfl

theorem avg_zero (n : ℕ) : avg n 0 = 0 := by
  have q := avg_scale 0 (0 : V (n+1))
  simpa only [zero_smul] using q

theorem avg_mono (x : V (n+1)) (h : ∀ z, 0 ≤ x z) (z : Cube n) : 0 ≤ avg n x z := by
  induction n with
  | zero =>
    exact div_nonneg (add_nonneg (h _) (h _)) (by norm_num : (0:ℝ) ≤ 2)
  | succ n ih =>
    cases z with
    | inl i => exact ih (lo x) (fun z => h _) i
    | inr i => exact ih (hi x) (fun z => h _) i

theorem lo_walsh (x : V (n+1)) :
    lo (walsh (n+1) x) = (2*f) • walsh n (avg n x) := by
  induction n with
  | zero =>
    rw [walsh,walsh,lo_scale,lo_add,dlo0,alo0]
    funext z
    cases z
    change f*(x (Sum.inl ()) + x (Sum.inr ())) =
      2*f*((x (Sum.inl ()) + x (Sum.inr ()))/2)
    ring
  | succ n ih =>
    rw [walsh,lo_scale,lo_add,dlo,alo,ih,ih,dscale,ascale,← smul_add,walsh,avg_lo,avg_hi]
    rw [smul_smul,smul_smul (2*f),mul_comm f]

theorem positive_lo (x : V (n+1)) (h : ∀ z, 0 ≤ walsh (n+1) x z) (z : Cube n) :
    0 ≤ walsh n (lo x) z := by
  have b := avg_mono _ h z
  rw [first,Pi.smul_apply,smul_eq_mul] at b
  exact nonneg_of_mul_nonneg_right b f_pos

theorem positive_avg (x : V (n+1)) (h : ∀ z, 0 ≤ walsh (n+1) x z) (z : Cube n) :
    0 ≤ walsh n (avg n x) z := by
  have e : 0 ≤ lo (walsh (n+1) x) z := h _
  rw [lo_walsh,Pi.smul_apply,smul_eq_mul] at e
  exact nonneg_of_mul_nonneg_right e (mul_pos (by norm_num) f_pos)

end
end Theory.KitaevCut.KinkWindow
