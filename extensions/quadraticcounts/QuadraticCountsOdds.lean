import QuadraticCountsDeviation

/-! A binomial row tilted to put its mean at the desired coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.QuadraticCounts
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open Insertions
open TiltedReturns
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}
variable {a b r t : ℝ}

def odds (l i : ℕ) : ℝ := (i:ℝ)/((l:ℝ)-i)
def term (l i j : ℕ) := (l.choose j:ℝ) * odds l i ^ j
def flow (l i j : ℕ) := (j:ℝ)*term l i j

theorem odds_pos (hi : i < l) : 0 ≤ odds l i := by
  have hh : (i:ℝ) < l := by exact_mod_cast hi
  exact div_nonneg (by positivity) (sub_nonneg.mpr hh.le)

theorem odds_eq (hi : i < l) : ((l:ℝ)-i)*odds l i = i := by
  have hh : (i:ℝ) < l := by exact_mod_cast hi
  rw [odds,mul_div_cancel₀ _ (sub_ne_zero.mpr hh.ne')]

theorem center_pos (hi : i < l) : 0 < odds l i ^ i := by
  by_cases hz : i = 0
  · rw [hz,pow_zero];norm_num
  have hh : (i:ℝ) < l := by exact_mod_cast hi
  exact pow_pos (div_pos (by positivity) (sub_pos.mpr hh)) i

theorem term_nn (hi : i < l) (j : ℕ) : 0 ≤ term l i j :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (odds_pos hi) _)

theorem term_sum (l i : ℕ) : (∑ j ∈ Finset.range (l+1), term l i j) = (1+odds l i)^l := by
  rw [add_comm 1,add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [term,one_pow,mul_one,mul_comm]

theorem flow_step (hj : j ≤ l) (i : ℕ) :
    flow l i (j+1) = ((l:ℝ)-j)*odds l i * term l i j := by
  have h := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq l j)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hj] at h
  rw [flow,term,term,pow_succ]
  linarith only [congrArg (fun t => t * odds l i^j * odds l i) h]

theorem flow_eq (hi : i < l) (hj : j ≤ l) :
    flow l i j - flow l i (j+1) =
    (1+odds l i)*((j:ℝ)-i)*term l i j := by
  rw [flow_step hj,flow]
  linarith only [congrArg (fun t => t * term l i j) (odds_eq hi)]

end
end Theory.KitaevPauli.Ring.QuadraticCounts
