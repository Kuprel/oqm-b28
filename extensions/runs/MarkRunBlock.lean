import MarkRunGain

/-!
# A sufficiently large increase forces a consecutive block of increases
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.MarkRun
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter PathGap Central
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a r s t p q K x y α β d δ ε ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Real

theorem nearly (h : 0 ≤ s) (hd : d ∈ Icc (0:ℝ) 1) (ht : s-t ≤ d*s/2) :
    s ≤ exp d * t := by
  have ht0 : 0 ≤ t := by nlinarith [hd.2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp d) ht0)
  have h1 := mul_nonneg hd.1 (sub_nonneg.mpr hd.2)
  nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ d+1 by linarith [hd.1]),
    mul_nonneg h1 h]

theorem slow (n : ℕ) (hk : 9 ≤ k) (hj : 5*j ≤ k) (hd : d ∈ Icc (0:ℝ) 1)
    (hi : 2*(k:ℝ)*x ≤ j+1) (hg : extrasMean n k j ≤ barrier k j + x*d/3*k) :
    ratio n k (j+1) ≤ exp d * ratio n k j := by
  have hs := share_lower (show 2*j ≤ k by omega) (by omega)
  have ht : 0 ≤ share k j := le_trans (by positivity) hs
  apply ratio_le n (by omega) _
  apply nearly ht hd
  unfold extrasMean at hg
  have hy : 2*(k:ℝ)*x ≤ 3*share k j := by linarith only [hi,hs]
  have hf := mul_le_mul_of_nonneg_left hy hd.1
  unfold share at hf ⊢
  linarith only [hg,hf]

theorem block (n : ℕ) (hk : 9 ≤ k) (hj : 5*j ≤ k)
    (hx : x ≤ 1/12) (hd : d ∈ Icc (0:ℝ) 1) (hi : 2*(k:ℝ)*x ≤ j+1)
    (h : exp d * ratio n k j < ratio n k (j+1)) (hl : j ≤ l)
    (hw : (l:ℝ) ≤ j + x*d/3*k) : jump n k l := by
  have h1 : x*d ≤ 1/12 := by
    linarith only [mul_le_mul_of_nonneg_right hx hd.1,hd.2]
  have he : 5*(j:ℝ) ≤ k := by exact_mod_cast hj
  have h2 : 3*(l:ℝ) ≤ k := by
    linarith only [he,hw,mul_le_mul_of_nonneg_right h1
      (show (0:ℝ) ≤ k by positivity),Nat.cast_nonneg (α:=ℝ) k]
  have hv : 3*l ≤ k := by exact_mod_cast h2
  rw [jump_iff n (show l < k by omega)]
  have hf := lt_of_not_ge fun hg => h.not_ge (slow n hk hj hd hi hg)
  exact lt_of_le_of_lt (barrier_inc hl hv hk)
    ((lt_of_le_of_lt (by linarith only [hw]) hf).trans_le (extra_mono n hl (by omega)))

end
end Theory.KitaevPauli.Ring.MarkRun
