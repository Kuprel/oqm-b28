import SiteBitsEntry

/-!
# Evaluate a pair of signed flips on packed columns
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

def pairCode (n i X : ℕ) : ℤ :=
  signedPerm width n i i X + signedPerm width n (i+1) i X

def shifted (n i F : ℕ) : ℤ :=
  pairCode n i F - pairCode n i (broadcast width (2^n) (2^127))

theorem ev_twins (hi : i < n) (hx : X < 2^(width*2^n)) :
    ev width (twins i (raw width n X)) = pairCode n i X := by
  unfold twins
  rw [ev_add,ev_term (by decide) hi.le hi.le hx,ev_term (by decide) hi hi.le hx]
  rfl

theorem twins_sub (i : ℕ) (v w : Cube n → ℤ) :
    twins i (fun x => v x - w x) = (fun x => twins i v x - twins i w x) := by
  funext x
  unfold twins term
  ring

theorem ev_shifted (hi : i < n) (hf : small width 127 (2^n) F = true) :
    ev width (twins i (bias 127 n F)) = shifted n i F := by
  have hi' : 2^127 < 2^width := by decide
  have hu : raw width n (broadcast width (2^n) (2^127)) = fun _ => (2:ℤ)^127 := by
    funext j
    rw [raw,dig_rep (by decide) (index_lt j) hi']
    push_cast
  unfold bias
  rw [twins_sub,ev_sub,← hu,ev_twins hi (small_true (by decide) hf).1,ev_twins hi
    (by rw [broadcast_eq (by decide)];exact pk_lt (fun _ _ => hi')),shifted]

theorem term_bound {v : Cube n → ℤ} {U : ℤ} (h : ∀ x, |v x| ≤ U) (j k : ℕ) (x : Cube n) :
    |term v j k x| ≤ U := by
  have e := h (flip n k x)
  unfold term CutBits.sign
  split <;> simpa using e

theorem twins_bound {v : Cube n → ℤ} {U : ℤ} (h : ∀ x, |v x| ≤ U) (i : ℕ) (x : Cube n) :
    |twins i v x| ≤ U + U :=
  (abs_add_le _ _).trans (add_le_add (term_bound h i i x) (term_bound h (i+1) i x))

def firstCheck (n i F : ℕ) : Bool := ok n (shifted n i F)

theorem sign_ok (hi : i < n) (hf : small width 127 (2^n) F = true)
    (hg : firstCheck n i F = true) :
    ∀ x, 0 ≤ lower n i (bias 127 n F) (bias 127 n F) x := by
  have hb : fits (twins i (bias 127 n F)) :=
    fun x => (twins_bound (bias_bound (by decide) hf) i x).trans (by decide)
  intro x
  have h := ok_le hg (ev_shifted hi hf) hb x
  rw [twice hi] at h
  omega

end
end Theory.KitaevCut.SiteBits
