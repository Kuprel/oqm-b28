import MarkRunOrder

/-!
# The threshold for the mean number of extra moves
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.MarkRun
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter PathGap Central
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a r s t p q K x y α β d δ ε ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

def barrier (k j : ℕ) : ℝ := (k:ℝ)*(j+1)/(2*k-j)

def share (k j : ℕ) : ℝ := ((j:ℝ)+1)-barrier k j

theorem denom (hj : j < k) : 0 < 2*(k:ℝ)-j := by
  have hh : (j:ℝ) < k := by exact_mod_cast hj
  linarith [(Nat.cast_nonneg (α:=ℝ) j)]

theorem share_formula (hj : j < k) :
    share k j = ((j:ℝ)+1)*(k-j)/(2*k-j) := by
  have h := denom hj
  unfold share barrier
  have hp : 0 < (k:ℝ)*2-j := by linarith only [h]
  field_simp
  ring

theorem share_lower (hj : 2*j ≤ k) (hk : 0 < k) :
    ((j:ℝ)+1)/3 ≤ share k j := by
  have hg : j < k := by omega
  have ht : 2*(j:ℝ) ≤ k := by exact_mod_cast hj
  rw [share_formula hg,le_div_iff₀ (denom hg)]
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (j:ℝ)+1 by positivity)]

theorem barrier_inc (hj : j ≤ l) (hl : 3*l ≤ k) (hk : 9 ≤ k) :
    barrier k l ≤ barrier k j + ((l:ℝ)-j) := by
  have hp := denom (show j < k by omega)
  have hq := denom (show l < k by omega)
  have he : (j:ℝ) ≤ l := by exact_mod_cast hj
  have hf : 3*(l:ℝ) ≤ k := by exact_mod_cast hl
  have hg : 9 ≤ (k:ℝ) := by exact_mod_cast hk
  have hx : (k:ℝ)*(2*k+1) ≤ (2*k-l)*(2*k-j) := by
    have ht := mul_self_le_mul_self (show (0:ℝ) ≤ 5*k/3 by positivity)
      (show 5*(k:ℝ)/3 ≤ 2*k-l by linarith)
    have hu := mul_le_mul_of_nonneg_left (show 2*(k:ℝ)-l ≤ 2*k-j by linarith) hq.le
    nlinarith only [ht,hu,hg]
  have hp' : 0 < (k:ℝ)*2-j := by linarith only [hp]
  have hq' : 0 < (k:ℝ)*2-l := by linarith only [hq]
  unfold barrier
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr he)]

end
end Theory.KitaevPauli.Ring.MarkRun
