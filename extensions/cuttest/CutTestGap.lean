import CutTestSlope

/-!
# A second application of the integer charge
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

set_option exponentiation.threshold 512

variable {v w y z : Cube n → ℤ}

variable {J : ℕ}

def first (n : ℕ) (p : ℤ) (Z J : ℕ) : Bool :=
  small width 236 (2^n) J &&
  decide (charge width n Z p den = (J:ℤ) - spread n ((2:ℤ)^236))

theorem Valid.first_ok (hc : Valid n p h a X Y Z) (hf : first n p Z J = true) :
    mix p den (raw width n Z) = bias 236 n J := by
  simp only [first,Bool.and_eq_true,decide_eq_true_eq] at hf
  apply ev_eq (s := width)
  · rw [ev_mix (by decide) (small_true (by decide) hc.trd).1,
      ev_bias (by decide) hf.1,hf.2]
  intro i
  have u := abs_le.mp (hc.applied (raw_tiny hc.trd) i)
  have v := abs_le.mp (bias_bound (by decide) hf.1 i)
  rw [abs_lt];unfold width at u ⊢;omega

def extra (n : ℕ) (x : Cube n) : ℤ := if x = vac n then (2:ℤ)^342 else 0

theorem ev_extra (n : ℕ) : ev width (extra n) = (2:ℤ)^342 := by
  simp [ev,extra,index_zero]

def gap (n : ℕ) (p h : ℤ) (J : ℕ) : Bool :=
  ok n ((offset n 236 J p den - spread n (limit n h+1)) + (2:ℤ)^342)

theorem Valid.gap_ok (hc : Valid n p h a X Y Z) (hf : first n p Z J = true)
    (hg : gap n p h J = true) :
    ∀ i, i ≠ vac n → limit n h < mix p den (mix p den (raw width n Z)) i := by
  have eq := hc.first_ok hf
  have H := hc.limit_bound
  have g : ∀ i, 0 ≤ (mix p den (mix p den (raw width n Z)) i - (limit n h+1)) + extra n i := by
    apply ok_le hg
    · simp only [first,Bool.and_eq_true] at hf
      rw [ev_add,ev_sub,ev_extra,ev_spread,eq,mix_bias (by decide) hf.1]
    intro i
    have u := abs_le.mp (hc.twice (raw_tiny hc.trd) i)
    have v : 0 ≤ extra n i ∧ extra n i ≤ (2:ℤ)^342 := by
      unfold extra;split <;> decide
    dsimp only;rw [abs_le];omega
  intro i hi
  have H := g i
  rw [extra,ite_eq_right hi] at H
  omega

def passes (n : ℕ) (p h a : ℤ) (X Y Z J : ℕ) : Bool :=
  input n p h a X Y Z && box n a X Z && slopeCheck n a 0 X Y &&
  slopeCheck n a 1 X Y && residual n p h a X && first n p Z J && gap n p h J

theorem cert_of_passes (hc : passes n p h a X Y Z J = true) :
    Cert p h a (raw width n X) (bias 127 n Y) (raw width n Z) := by
  simp only [passes,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hi,hb⟩,hs⟩,ht⟩,hr⟩,hf⟩,hg⟩ := hc
  have c := input_true hi
  have d := c.bounds hb
  exact ⟨c.toSizes,c.anchor,c.fixed,d.1,d.2,c.slope_ok (by decide) hs,
    c.slope_ok (by decide) ht,c.residual_ok hr,c.gap_ok hf hg⟩


def Enclosed (n : ℕ) (p h : ℤ) : Prop :=
  (∃! t : ℝ, 0 < t ∧ (D t n).det = 0) ∧
  (∀ t : ℝ, 0 < t → (D t n).det = 0 → |t-p/(den:ℝ)| < h/(den:ℝ)) ∧
  (∀ t : ℝ, 0 < t → (D t n).det = 0 → ∀ u, Good (D t n) u 0 →
    0 < u ⬝ᵥ (direction n *ᵥ u))

theorem enclosed (hc : passes n p h a X Y Z J = true) : Enclosed n p h :=
  (cert_of_passes hc).check.result

end
end Theory.KitaevCut.CutBits
