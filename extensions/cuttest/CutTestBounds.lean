import CutTestInteger

/-!
# Magnitude bounds for intermediate values
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

set_option exponentiation.threshold 512

variable {v w y z : Cube n → ℤ}

theorem Sizes.p_le (hc : Sizes n p h a) : |p| ≤ den := by
  have := hc.numerator
  have := hc.low
  have := hc.high
  rw [abs_le]
  omega

theorem Sizes.product (hc : Sizes n p h a) : 0 ≤ h*a ∧ h*a ≤ (2:ℤ)^208 := by
  have hh := hc.numerator
  have ha := hc.margin
  exact ⟨by positivity,(mul_le_mul (hc.low.trans (le_abs_self p |>.trans hc.p_le))
    hc.max ha.le (by decide)).trans (by decide)⟩

theorem Sizes.limit_bound (hc : Sizes n p h a) :
    0 ≤ limit n h ∧ limit n h ≤ (2:ℤ)^320 := by
  have hh := hc.numerator
  have hy := hc.low.trans ((le_abs_self p).trans hc.p_le)
  have hx : (n+1:ℤ)^2 ≤ 31^2 := pow_le_pow_left₀ (by positivity) (by have := hc.count;omega) _
  unfold limit
  refine ⟨by unfold den cap;positivity,?_⟩
  calc
    _ ≤ 18*(31:ℤ)^2*den*den*cap := by
      have hd : 0 ≤ den := by decide
      have hu : 0 ≤ cap := by decide
      gcongr
    _ ≤ _ := by decide

theorem mix_bound (hn : n ≤ 30) (hp : |p| ≤ den) (hL : |L| ≤ den)
    (hv : ∀ x, |v x| ≤ (2:ℤ)^r) (x : Cube n) :
    |mix p L v x| ≤ (2:ℤ)^(r+104) := by
  have hi := inc_le n v (by positivity) hv x
  have hj := act_le 0 n v (by positivity) hv x
  rw [abs_zero,mul_zero,zero_add] at hj
  have h₁ : 5*(n:ℤ)+3 ≤ 153 := by omega
  have h₂ : 2*(n:ℤ)+1 ≤ 61 := by omega
  have hd : 0 ≤ den := by decide
  rw [mix]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  calc
    _ ≤ den * (153 * (2:ℤ)^r) + den * (61 * (2:ℤ)^r) :=
      add_le_add (mul_le_mul hp (hi.trans (by gcongr)) (abs_nonneg _) hd)
        (mul_le_mul hL (hj.trans (by gcongr)) (abs_nonneg _) hd)
    _ = (den*214)*(2:ℤ)^r := by ring
    _ ≤ _ := by rw [pow_add,mul_comm ((2:ℤ)^r)];gcongr;decide

abbrev tiny (v : Cube n → ℤ) : Prop := ∀ x, |v x| ≤ (2:ℤ)^128

theorem raw_tiny (hx : small width 112 (2^n) X = true) : tiny (raw width n X) := by
  intro x
  have u := raw_bound (by decide) hx x
  rw [abs_le];omega

theorem bias_tiny (hx : small width 127 (2^n) X = true) : tiny (bias 127 n X) :=
  fun x => (bias_bound (by decide) hx x).trans (by decide)

theorem Sizes.applied (hc : Sizes n p h a) (hv : tiny v) (x : Cube n) :
    |mix p den v x| ≤ (2:ℤ)^232 := mix_bound hc.count hc.p_le (by decide) hv x

theorem Sizes.twice (hc : Sizes n p h a) (hv : tiny v) (x : Cube n) :
    |mix p den (mix p den v) x| ≤ (2:ℤ)^336 :=
  mix_bound hc.count hc.p_le (by decide) (hc.applied hv) x


end
end Theory.KitaevCut.CutBits
