import ConeWeightsBound

/-!
# The physical endpoint in the gauge used for the integer calculation
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.ConeWeights
open InverseCone KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {N : ℕ}

def signedLift (v : Bits N → ℝ) : Bits N → ℂ :=
  fun x => ↑(gauge x * v x)

/-- Each occupied site before j contributes one minus sign. -/
def pref (x : Bits N) (j : Fin N) : ℝ :=
  ∏ i ∈ Finset.Iio j, -z (x i)

theorem pref_gauge (x : Bits N) (j : Fin N) :
    pref x j = (-1:ℝ)^j.val * ∏ i ∈ Finset.Iio j, z (x i) := by
  simp only [pref, ← neg_one_mul (z _), Finset.prod_mul_distrib,Finset.prod_const,
    Fin.card_Iio]

theorem flip_gauge (x : Bits N) (j : Fin N) (v : Bits N → ℝ) :
    (b j *ᵥ signedLift v) x = ↑(gauge x * (pref x j * v (flip j x))) := by
  rw [b_action,← Complex.ofReal_prod,signedLift,gauge_flip,pref_gauge,← Complex.ofReal_mul]
  congr 1
  ring

theorem bsum_gauge (v : Bits N → ℝ) :
    bsum N *ᵥ signedLift v = signedLift (fun x => ∑ j, pref x j * v (flip j x)) := by
  funext x
  rw [bsum,sum_mulVec,Finset.sum_apply]
  change _ = ((gauge x * ∑ j, pref x j * v (flip j x):ℝ):ℂ)
  simp only [flip_gauge,Finset.mul_sum,Complex.ofReal_sum]

variable [NeZero N]

def halfStep (v : Bits N → ℝ) (x : Bits N) : ℝ :=
  ∑ i : Fin N, if x i = 0 then pref x (i+1) * v (flip (i+1) x) else 0

theorem endpoint_gauge (v : Bits N → ℝ) :
    charge N (1/2) *ᵥ signedLift v = signedLift (halfStep v) := by
  funext x
  rw [charge_action]
  change _ = ((gauge x * halfStep v x:ℝ):ℂ)
  rw [halfStep,Finset.mul_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [flip_gauge]
  by_cases h : x i = 0 <;> norm_num [z,h]

def stencil (v : Bits N → ℝ) (x : Bits N) : ℝ :=
  ∑ j, pref x j * halfStep v (flip j x)

theorem stencil_eq (v : Bits N → ℝ) :
    bsum N *ᵥ (charge N (1/2) *ᵥ signedLift v) = signedLift (stencil v) := by
  rw [endpoint_gauge,bsum_gauge]
  rfl

end
end Theory.KitaevPauli.Ring.ConeWeights
