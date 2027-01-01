import SiteBitsTwins

/-!
# One packed inequality checks every row at a given endpoint
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Theory.KitaevCut.SiteBits
open Matrix Filter Set Join KitaevLimit Split TiltField Theory.KitaevCut.Localization
open SiteProof CutBits PackedCut Barrier
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}
set_option exponentiation.threshold 512
variable {X Y Z J F : ℕ} {P H M e : ℤ} {w z f : Cube n → ℤ}

def base (i : ℕ) (e : ℤ) (w z f : Cube n → ℤ) (x : Cube n) : ℤ :=
  2 * mix e den f x + den * (twins i w x - 2 * term z 0 i x) - 1

def baseCheck (n i : ℕ) (e : ℤ) (X Z F : ℕ) : Bool :=
  ok n (2 * offset n 127 F e den +
      den * (pairCode n i X - 2 * signedPerm width n 0 i Z) - spread n 1)

theorem base_size (hn : n ≤ 30) (he : |e| ≤ den)
    (hw : tiny w) (hz : tiny z) (hf : tiny f) :
    fits (base i e w z f) := by
  intro x
  have a := abs_le.mp (mix_bound hn he (L := den) (by decide) hf x)
  have b := abs_le.mp (twins_bound hw i x)
  have c := abs_le.mp (term_bound hz 0 i x)
  unfold den at a
  unfold base den
  rw [abs_le]
  omega

theorem base_sound (hi : i < n) (hz : ∀ x, 0 ≤ z x)
    (hb : ∀ x, 0 ≤ base i e w z f x) : ∀ x, 0 < score i e w z f x := by
  intro x
  have h := hb x
  have h1 := (envelope hi w z hz x).1
  have h2 : term z 0 i x = z (flip n i x) := by
    unfold term CutBits.sign
    simp [par]
  rw [base,twice hi,h2] at h
  unfold score den at *
  omega

theorem base_ok (hi : i < n) (hn : n ≤ 30) (he : |e| ≤ den)
    (hx : small width 112 (2^n) X = true)
    (hz : small width 112 (2^n) Z = true)
    (hf : small width 127 (2^n) F = true)
    (hc : baseCheck n i e X Z F = true) :
    ∀ x, 0 < score i e (raw width n X) (raw width n Z) (bias 127 n F) x := by
  apply base_sound hi (fun _ => Int.natCast_nonneg _)
  apply ok_le hc _ (base_size hn he (raw_tiny hx) (raw_tiny hz) (bias_tiny hf))
  unfold base
  rw [ev_sub,ev_add,ev_mul,ev_mul,ev_sub,ev_mul,ev_spread,
    mix_bias (by decide) hf,ev_twins hi (small_true (by decide) hx).1,
    ev_term (by decide) (Nat.zero_le _) hi.le (small_true (by decide) hz).1]

end
end Theory.KitaevCut.SiteBits
