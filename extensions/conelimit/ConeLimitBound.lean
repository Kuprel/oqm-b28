import ConeLimitFailure
import Kitaev.SpinBase

/-!
# An unconditional limit on inverse-charge certificates for the entire cone
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Theory.KitaevPauli.Ring.ConeLimit
open InverseCone ConeWeights ConeSquare KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}

/-- The six-site lower certificate alone suffices here. -/
theorem large_energy (hn : 10^65 ≤ n+3) : 10^10 ≤ 2 * ringE (5/11) n := by
  have ht := KitaevSpin.six (α := 5/11) (by constructor <;> norm_num)
  have hw := (abs_le.mp (KitaevLimit.ring_error (α := 5/11)
    (by constructor <;> norm_num) n)).1
  have h : (10:ℝ)^65 ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast hn
  linarith only [h,hw,mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg (α := ℝ) (n+3))]

theorem negative_product (hn : 10^65 ≤ n+3) :
    form (5/11) (trial (n+3)) < -(3/10) * nsq (trial (n+3)) := by
  have h : (10:ℝ)^65 ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast hn
  exact trial_negative (by linarith only [h]) (large_energy hn)

theorem excludes_squares (hn : 10^65 ≤ n+3) : ¬ Certificate n := by
  have h : (10:ℝ)^65 ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast hn
  exact finite_limit (by linarith only [h]) (large_energy hn)

theorem excludes_plain (hn : 10^65 ≤ n+3) : ¬ ConeWeights.Valid n :=
  fun h => excludes_squares hn (plain_implies h)

theorem bounded : ¬ ConeSquare.Cofinal ∧ ¬ ConeWeights.Unbounded := by
  constructor
  · intro h
    obtain ⟨n,hn,hv⟩ := h (10^65)
    exact excludes_squares (hn.trans (Nat.le_add_right n 3)) hv
  intro h
  obtain ⟨n,hn,hv⟩ := h (10^65)
  exact excludes_plain (hn.trans (Nat.le_add_right n 3)) hv

end
end Theory.KitaevPauli.Ring.ConeLimit
