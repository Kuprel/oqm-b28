import CutBitsAction

/-!
# Componentwise order checked by masking high bits
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

set_option exponentiation.threshold 512

abbrev width : ℕ := 352

def ok (n : ℕ) (a : ℤ) : Bool :=
  decide (0 ≤ a) && small width 350 (2^n) a.toNat

abbrev fits (v : Cube n → ℤ) : Prop := ∀ x, |v x| ≤ (2:ℤ)^344

theorem raw_bound (hr : 2*2^r < 2^width) (h : small width r (2^n) X = true) (x : Cube n) :
    0 ≤ raw width n X x ∧ raw width n X x < 2*(2:ℤ)^r := by
  have d := (small_true hr h).2 _ (index_lt x)
  exact ⟨Int.natCast_nonneg _,by unfold raw;exact_mod_cast d⟩

theorem ok_le {v : Cube n → ℤ} (hc : ok n a = true) (he : ev width v = a)
    (hb : fits v) : ∀ x, 0 ≤ v x := by
  rw [ok,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hr : 2*2^350 < 2^width := by decide
  have d := ev_raw (small_true hr hc.2).1
  rw [Int.toNat_of_nonneg hc.1] at d
  have eq : v = raw width n a.toNat := by
    apply ev_eq (he.trans d.symm)
    intro x
    have u := raw_bound hr hc.2 x
    have w := abs_le.mp (hb x)
    rw [abs_lt]
    norm_num [width] at u w ⊢
    omega
  rw [eq]
  exact fun _ => Int.natCast_nonneg _

def spread (n : ℕ) (a : ℤ) : ℤ := a * ↑(broadcast width (2^n) 1)

theorem ev_spread (n : ℕ) (a : ℤ) :
    ev width (fun _ : Cube n => a) = spread n a := by
  have e := ev_mul (fun _ : Cube n => ((1:ℕ) : ℤ)) width a
  rw [ev_const (by decide) _ (by decide)] at e
  simp only [Nat.cast_one,mul_one] at e
  exact e

def bias (r n X : ℕ) : Cube n → ℤ :=
  fun x => raw width n X x - (2:ℤ)^r

theorem bias_bound (hr : 2*2^r < 2^width) (h : small width r (2^n) X = true) (x : Cube n) :
    |bias r n X x| ≤ (2:ℤ)^r := by
  unfold bias
  have u := raw_bound hr h x
  rw [abs_le];omega

theorem ev_bias (hr : 2*2^r < 2^width) (h : small width r (2^n) X = true) :
    ev width (bias r n X) = (X:ℤ) - spread n ((2:ℤ)^r) := by
  unfold bias
  rw [ev_sub,ev_raw (small_true hr h).1,ev_spread]

def offset (n r X : ℕ) (p L : ℤ) : ℤ :=
  charge width n X p L - charge width n (broadcast width (2^n) (2^r)) p L

theorem mix_bias (hr : 2*2^r < 2^width) (h : small width r (2^n) X = true)
    (p L : ℤ) : ev width (mix p L (bias r n X)) = offset n r X p L := by
  have hi : 2^r < 2^width := by omega
  have hu : raw width n (broadcast width (2^n) (2^r)) = fun _ => (2:ℤ)^r := by
    funext i
    rw [raw,dig_rep (by decide) (index_lt i) hi]
    push_cast;rfl
  unfold bias
  rw [mix_sub,ev_sub,← hu,ev_mix (by decide) (small_true hr h).1,
    ev_mix (by decide) (by rw [broadcast_eq (by decide)];exact pk_lt (fun _ _ => hi)),offset]


end
end Theory.KitaevCut.CutBits
