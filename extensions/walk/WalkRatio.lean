import WalkPower
import WalkSeed

/-!
# Error estimate from an exponential overlap

For a matrix of dimension 2^n it suffices to take kn iterations.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevCut.Walk
open Splice _root_.Theory.KitaevCut.Localization Descent Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}

def keep (k : ℕ) : ℝ := (k:ℝ)/((k:ℝ)+1)

theorem half (hk : 0 < k) : (keep k)^k ≤ 1/2 := by
  have h : 0 < (k:ℝ) := by exact_mod_cast hk
  have hp := one_add_mul_le_pow (a := 1/(k:ℝ)) (by linarith [one_div_pos.mpr h]) k
  rw [mul_one_div,div_self h.ne'] at hp
  have hu : keep k = (1 + 1/(k:ℝ))⁻¹ := by
    rw [keep]
    field_simp
  rw [hu,inv_pow,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hp])

theorem attenuate (hn : 0 < n) (hk : 0 < k) (hr : 0 < r) :
    (2:ℝ)^n * ((keep k * r)^2)^(k*n) < (r^2)^(k*n) := by
  have h₁ : 0 < keep k := by unfold keep; positivity
  have hh : 2*((keep k)^k)^2 < 1 := by
    nlinarith only [half hk, pow_pos h₁ k]
  have hd : (2*((keep k)^k)^2)^n < 1 := pow_lt_one₀ (by positivity) hh hn.ne'
  rw [mul_pow, mul_pow,← mul_assoc, pow_mul (keep k ^ 2),← mul_pow,pow_right_comm (keep k) 2 k]
  exact mul_lt_of_lt_one_left (by positivity) hd

theorem power_bound {A : Mat n} {w x : Cube n → ℝ}
    (hn : 0 < n) (hk : 0 < k) (hr : 0 < r)
    (hs : Aᵀ = A) (hp : ∀ v, 0 ≤ v ⬝ᵥ (A *ᵥ v))
    (hw : w ⬝ᵥ w = 1) (he : A *ᵥ w = r • w)
    (hx : x ⬝ᵥ x = 1) (hc : 1 ≤ (2:ℝ)^n * (w ⬝ᵥ x)^2) :
    let v := A^(k*n) *ᵥ x
    0 < v ⬝ᵥ v ∧ (keep k * r) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
  intro v
  have h₂ : (r^2)^(k*n) ≤ (2:ℝ)^n * (v ⬝ᵥ v) := by
    have hu := InverseMoment.projection hw v
    unfold v at hu
    rw [retained hs he, mul_pow, pow_right_comm r] at hu
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (pow_nonneg (by norm_num) n))
    rw [mul_left_comm]
    exact le_mul_of_one_le_right (by positivity) hc
  constructor
  · exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h₂) (by positivity)
  · apply le_of_not_gt
    intro h
    have ha : 0 < keep k * r := by unfold keep; positivity
    have hh := backward_power (m := k*n) (x := x) hs hp ha h
    rw [hx,mul_one] at hh
    exact (attenuate hn hk hr).not_ge
      (h₂.trans (mul_le_mul_of_nonneg_left hh (by positivity)))

end
end Theory.KitaevCut.Walk
