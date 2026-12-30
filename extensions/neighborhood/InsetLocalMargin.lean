import InsetChargeFormEnds
import InsetChargeBound

/-!
# A strict radius absorbs the length dependence of the charge
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace Theory.KitaevCut.Inset.Neighborhood
open Ends Galerkin Transfer Filter Topology Finset Matrix
noncomputable section

variable {r e t : ℝ} {p q a b u : Series} {n : ℕ}

theorem charge_margin (hu : Margin r u) (hr : 0 ≤ r)
    (he : e ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 2) :
    Margin r (flipCharge e t u) := by
  obtain ⟨s,hs,hw⟩ := hu
  obtain ⟨x,hx,hxs⟩ := exists_between hs
  have x0 : 0 < x := hr.trans_lt hx
  let d := (s/x)^2 - 1
  have hd : 0 < d := by
    have hq : 1 < s/x := (one_lt_div x0).mpr hxs
    unfold d
    nlinarith
  refine ⟨x,hx,Summable.of_nonneg_of_le (fun n => sq_nonneg _) ?_
    (Summable.mul_left (16/d) hw)⟩
  intro n
  have h1 : n*d ≤ ((s/x)^2)^n := by
    have h := one_add_mul_le_pow (show -2 ≤ d by linarith) n
    rw [show 1+d = (s/x)^2 by unfold d;ring] at h
    linarith
  have h2 : (x^n)^2*(16*n) ≤ 16/d*(s^n)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, div_pow, div_pow, le_div_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith
  rw [mul_pow,mul_pow (s^n),size_sq,size_sq]
  refine le_trans (mul_le_mul_of_nonneg_left (flip_mass_le he ht n u) (sq_nonneg _)) ?_
  rw [← mul_assoc, ← mul_assoc (16/d)]
  exact mul_le_mul_of_nonneg_right h2 (mass_nonneg _ _)

theorem plus_margin (hu : Margin r u) (hr : 0 ≤ r) (he : e ∈ Set.Icc (0:ℝ) 1) :
    Margin r (plus e u) := charge_margin hu hr he (by norm_num)

theorem bare_margin (hu : Margin r u) (hr : 0 ≤ r) (he : e ∈ Set.Icc (0:ℝ) 1) :
    Margin r (charge e u) := by
  simpa only [flipCharge,zero_smul,add_zero] using
    charge_margin hu hr he (show (0:ℝ) ∈ Set.Icc 0 2 by norm_num)

theorem graded_margin (hu : Margin r u) : Margin r (grade u) := by
  obtain ⟨s,hs,hw⟩ := hu
  have h (n : ℕ) : mass n (grade u) = mass n u := by
    unfold mass
    apply sum_congr rfl
    intro v _
    rw [layer, grade, mul_pow,pow_two (sign _),sign_square,one_mul]
    rfl
  exact ⟨s,hs,by simpa only [Weighted,size,h] using hw⟩

end
end Theory.KitaevCut.Inset.Neighborhood
