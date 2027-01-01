import ModalLocation

/-!
# A mode lying above twice the parameter forces an excess of extra moves
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Modal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter PathGap Central MarkRun Real
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a r s t p q K x y α β d h g z w v δ ε ξ η : ℝ}
variable {u : Config n} {T : Finset (Fin (n+3))}

theorem Peak.previous (P : Peak n (j+1) x) (hx : x ∈ Ioc (0:ℝ) (1/12)) :
    (count n (steps n) j:ℝ)*(1-x) ≤ (count n (steps n) (j+1):ℝ)*x := by
  have hh := P.top j (le_trans (Nat.le_succ _) P.mem)
  have hg := hx.1
  have hp : 0 < 1-x := by linarith [hx.2]
  have he := trials_ge P.mem
  rw [scaled,scaled,profile,profile,
    show trials n-j = trials n-(j+1)+1 by omega,pow_succ (1-x),pow_succ x] at hh
  field_simp at hh
  linarith only [hh]

theorem Peak.mean (P : Peak n (j+1) x) (hx : x ∈ Ioc (0:ℝ) (1/12)) :
    copiesMean n (steps n) j ≤ ((steps n:ℝ)-j)*x/(1-x) := by
  have hh := P.previous hx
  have hj : j ≤ steps n := le_trans (Nat.le_succ _) P.mem
  have hp : 0 < 1-x := by linarith [hx.2]
  rw [copiesMean,Nat.cast_sub hj,div_le_div_iff₀ (positive n P.mem) hp]
  linarith only [mul_le_mul_of_nonneg_left hh
    (sub_nonneg.mpr (show (j:ℝ) ≤ steps n by exact_mod_cast hj))]

theorem margin (hx : x ∈ Ioc (0:ℝ) (1/12)) (hj : 2*j ≤ k) (hk : 0 < k)
    (h : 0 ≤ (j:ℝ)+1-(2*k+1)*x) :
    ((j:ℝ)+1-(2*k+1)*x)/4 ≤ share k j - ((k:ℝ)-j)*x/(1-x) := by
  have hf : j < k := by omega
  have hp : 0 < 1-x := by linarith [hx.2]
  have hq := denom hf
  have he : 2*(j:ℝ) ≤ k := by exact_mod_cast hj
  have hx' : (2*(k:ℝ)-j)*(1-x) ≤ 4*((k:ℝ)-j) := by
    nlinarith only [mul_nonneg hq.le hx.1.le,he,Nat.cast_nonneg (α:=ℝ) j]
  rw [share_formula hf,div_sub_div _ _ hq.ne' hp.ne',
    div_le_div_iff₀ (by norm_num) (mul_pos hq hp)]
  linarith only [mul_le_mul_of_nonneg_left hx' h]

theorem Peak.excess (P : Peak n (j+1) x) (hx : x ∈ Ioc (0:ℝ) (1/12))
    (hj : 2*j ≤ steps n) (h : 0 ≤ (j:ℝ)+1-(2*steps n+1)*x) :
    barrier (steps n) j + ((j:ℝ)+1-(2*steps n+1)*x)/4 ≤ extrasMean n (steps n) j := by
  have hs := margin hx hj (show 0 < steps n from lt_of_lt_of_le (by decide) (steps_ge n)) h
  unfold share at hs
  unfold extrasMean
  linarith only [P.mean hx,hs]

end
end Theory.KitaevPauli.Ring.Modal
