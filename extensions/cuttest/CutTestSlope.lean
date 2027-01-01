import CutTestBox

/-!
# Endpoint slopes and residuals
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

set_option exponentiation.threshold 512

variable {v w y z : Cube n → ℤ}

def slopeCheck (n : ℕ) (a b : ℤ) (X Y : ℕ) : Bool :=
  ok n ((charge width n X 1 0 + offset n 127 Y b 1) - spread n a)

theorem Valid.slope_ok (hc : Valid n p h a X Y Z)
    (hb : |b| ≤ den) (hg : slopeCheck n a b X Y = true) :
    ∀ i, a ≤ mix 1 0 (raw width n X) i + mix b 1 (bias 127 n Y) i := by
  have hx := (small_true (by decide) hc.fst).1
  have f : ∀ i, 0 ≤ (mix 1 0 (raw width n X) i + mix b 1 (bias 127 n Y) i) - a := by
    apply ok_le hg
    · rw [ev_sub,ev_add,ev_mix (by decide) hx,mix_bias (by decide) hc.snd,ev_spread]
    intro i
    have u := abs_le.mp (mix_bound hc.count (p := 1) (L := 0) (by decide) (by decide)
      (raw_tiny hc.fst) i)
    have v := abs_le.mp (mix_bound hc.count hb (L := 1) (by decide) (bias_tiny hc.snd) i)
    have := hc.margin
    have H := hc.max
    unfold cap at H
    dsimp only;rw [abs_le];omega
  exact fun i => sub_nonneg.mp (f i)

def residual (n : ℕ) (p h a : ℤ) (X : ℕ) : Bool :=
  let T := charge width n X p den
  let U := spread n (h*a-1)
  ok n (U-T) && ok n (U+T)

theorem Valid.residual_ok (hc : Valid n p h a X Y Z) (hg : residual n p h a X = true) :
    ∀ i, |mix p den (raw width n X) i| < h*a := by
  simp only [residual,Bool.and_eq_true] at hg
  have hx := (small_true (by decide) hc.fst).1
  have H := hc.product
  have f : ∀ i, 0 ≤ (h*a-1) - mix p den (raw width n X) i := by
    apply ok_le hg.1
    · rw [ev_sub,ev_spread,ev_mix (by decide) hx]
    intro i
    have := abs_le.mp (hc.applied (raw_tiny hc.fst) i)
    dsimp only;rw [abs_le];omega
  have g : ∀ i, 0 ≤ (h*a-1) + mix p den (raw width n X) i := by
    apply ok_le hg.2
    · rw [ev_add,ev_spread,ev_mix (by decide) hx]
    intro i
    have := abs_le.mp (hc.applied (raw_tiny hc.fst) i)
    dsimp only;rw [abs_le];omega
  intro i
  have := f i
  have := g i
  rw [abs_lt];omega


end
end Theory.KitaevCut.CutBits
