import GrowthScale

/-!
# A large excess forces growth over a whole block
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Growth
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Probe Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

/-- The two consecutive raw counts obey the proposed upper bound. -/
def Quiet (n k d j : ℕ) : Prop :=
  d*j*count n k j ≤ d*(2*k+1-j)*count n k (j-1) + k*count n k j

theorem quiet_iff (n d : ℕ) (hl : 0 < j) (hj : j ≤ k) :
    Quiet n k d j ↔ (d:ℝ)*excess n k j ≤ k := by
  cases j with
  | zero => omega
  | succ j =>
    have hb : ((2*k+1-(j+1):ℕ):ℝ) = 2*(k:ℝ)-j := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hh : Quiet n k d (j+1) ↔
        (d:ℝ)*(j+1)*paths n k (j+1) ≤
          d*(2*(k:ℝ)-j)*paths n k j + k*paths n k (j+1) := by
      rw [← hb,Quiet,paths,paths]
      norm_cast
    rw [hh]
    conv_rhs => rw [← mul_le_mul_iff_left₀ (paths_pos n hj)]
    have ht := congrArg (fun u : ℝ => d*u) (excess_step n (show j < k from hj))
    constructor <;> intro h <;> linarith only [ht,h]

theorem spread (n : ℕ) (h : i ≤ j) (hj : 4*j ≤ k)
    (hv : (k:ℝ) < d*excess n k i) (hw : 4*d*(j-i) ≤ k) :
    (k:ℝ) < 2*d*excess n k j := by
  have hs := mul_le_mul_of_nonneg_left (persists n h hj) (Nat.cast_nonneg (α := ℝ) d)
  have hw' : 4*(d:ℝ)*(j-i) ≤ k := by
    rw [← Nat.cast_sub h]
    exact_mod_cast hw
  linarith only [hs,hv,hw']

theorem gain_one (n : ℕ) (hj : j < k)
    (hv : (k:ℝ) < 2*d*excess n k (j+1)) :
    1 ≤ 2*(d:ℝ)*(height n k (j+1) - height n k j) := by
  have hs := mul_le_mul_of_nonneg_left (height_lower n hj) (by positivity : 0 ≤ 2*(d:ℝ))
  have hh : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)+1 by positivity)
  linarith only [hs,hv,hh]

theorem gain (n : ℕ) (h : i ≤ j) (hj : 4*j ≤ k)
    (hv : (k:ℝ) < d*excess n k i) (hw : 4*d*(j-i) ≤ k) :
    (j:ℝ)-i ≤ 2*(d:ℝ)*(height n k j - height n k i) := by
  induction j,h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have hh := ih (by omega) (le_trans (Nat.mul_le_mul_left _ (by omega : j-i ≤ j+1-i)) hw)
    have hs := gain_one n (by omega : j < k) (spread n (by omega : i ≤ j+1) hj hv hw)
    rw [Nat.cast_add_one]
    linarith only [hh,hs]

theorem pass_quiet (hd : 4 ≤ d) (hs : 400*d^2 ≤ n+3) (hi : 0 < i)
    (hb : 6*i ≤ steps n) (hp : High n i) : Quiet n (steps n) d i := by
  rw [quiet_iff n d hi (by omega)]
  by_contra! hv
  let r := 100*d*(n+3)
  have hw : 4*d*r ≤ steps n := by
    rw [steps,show 4*d*r = 400*d^2*(n+3) by unfold r; ring,sq (n+3)]
    exact Nat.mul_le_mul_right _ hs
  have hh : 4*(i+r) ≤ steps n := by
    have ht := (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 4 hd)).trans hw
    omega
  have hg := gain n (show i ≤ i+r by omega) hh hv (by rwa [Nat.add_sub_cancel_left])
  have ht := height_cap (by omega : 0 < i+r) (by omega : i+r ≤ steps n)
  have hl := height_pass (by omega) hp
  rw [Nat.cast_add,add_sub_cancel_left,show (r:ℝ) = 100*(d:ℝ)*((n+3:ℕ):ℝ) by
    unfold r; push_cast; ring] at hg
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  linarith only [hg,mul_le_mul_of_nonneg_left (sub_le_sub ht hl) hd'.le,
    show 0 < (d:ℝ)*((n+3:ℕ):ℝ) by positivity]

end
end Theory.KitaevPauli.Ring.Growth
