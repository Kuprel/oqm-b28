import OddsCross

/-!
# Divergence of the inverse-radius signal at positive density
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Odds
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band Moving
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

def scale (n : ℕ) (x : ℝ) := √(2*bulk (reference x))*Turn.weight n

theorem one_weight (n : ℕ) : 1 ≤ Turn.weight n := by
  nlinarith only [weight_pos n,weight_sq n,show (0:ℝ) ≤ n by positivity]

theorem size (hx : x ∈ target) (n : ℕ) :
    2*scale n x - 5 ≤ |signed n (reference x)| ∧
    |signed n (reference x)| ≤ 3*scale n x+7 := by
  let r := reference x
  have hr := ref_pos hx
  have h0 : reference x ≤ 1 := by
    rw [reference,div_le_iff₀ (show 0 < 2-x by linarith [(interior hx).2])]
    linarith only [hx.2]
  have hh := abs_le.mp (Splice.signal_error hr n)
  change -2 ≤ scale n x - r/(2+r)*Splice.signal r n ∧
    scale n x - r/(2+r)*Splice.signal r n ≤ 2 at hh
  have hp := Fraction.pin_bounds hr n
  have h1 : 0 < 2+r := by dsimp [r]; positivity
  have h2 : 0 ≤ scale n x := mul_nonneg (Real.sqrt_nonneg _) (weight_pos n).le
  have h3 : 2*r/(2+r) ≤ r := by rw [div_le_iff₀ h1]; nlinarith only [sq_nonneg r]
  have h4 : 0 ≤ Splice.signal r n := zero_le_one.trans (Splice.signal_ge hr n)
  have h5 := mul_le_mul_of_nonneg_right h3 h4
  rw [mul_div_assoc,mul_assoc] at h5
  have h6 := mul_le_mul_of_nonneg_left hh.1 h1.le
  have e : (2+r) * (r/(2+r)*Splice.signal r n) = r*Splice.signal r n := by
    field_simp
  rw [mul_sub,e] at h6
  change r*Splice.signal r n-1 ≤ _ ∧ _ ≤ r*Splice.signal r n+1 at hp
  change r ≤ 1 at h0
  exact ⟨by linarith only [hh.2,h5,hp.1],
    by linarith only [hp.2,h6,h0,mul_le_mul_of_nonneg_right h0 h2]⟩

theorem bound (hn : 0 < n) (hx : x ∈ target) (ht : radiusAt n x ≤ 1/4) :
    scale n x - 5 ≤ chosen n x ∧ chosen n x ≤ 4 * scale n x + 11 := by
  have hs : -1 ≤ chosen n x := low_bound (radius_at hn (interior hx)).1
    (mode_good (radius_at hn (interior hx)).1 n)
  have hw : 1/Turn.weight n ≤ 1 := by
    rw [div_le_iff₀ (weight_pos n),one_mul]
    exact one_weight n
  have he : |chosen n x| ≤ chosen n x + 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨h1,h2⟩ := size hx n
  obtain ⟨h3,h4⟩ := both_ways hn hx ht
  exact ⟨by linarith only [hs,hw,he,h1,h4],
    by linarith only [le_abs_self (chosen n x),hw,h2,h3]⟩

end
end Theory.KitaevCut.Odds
