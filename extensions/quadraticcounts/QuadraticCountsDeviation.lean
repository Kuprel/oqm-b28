import QuadraticCountsCell

/-! The weighted error of each term is bounded by the corresponding return cost. -/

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

theorem step_cost (ha : 0 ≤ a) (hb : 0 ≤ b) (n l m : ℕ) :
    plug a b (pairRow^l) *
      (plug a b (rest (ends n m)) + cell (ends n m) 0 0*plug a b (rest (pairRow^m))) /
       (n+3:ℝ)^(m+1) =
    scaleAt a b^(l+m)*costAt a b n m := by
  have hs : 0 < scaleAt a b := lt_of_lt_of_le zero_lt_one (scale_one ha hb)
  rw [rest_plug (pairRow^m),zero_eval,pair_constant,Nat.cast_one,
     map_pow,map_pow,pair_eval,costAt,extra,ret_plug,zero_eval,pow_add]
  field_simp
  ring

theorem slice_error (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : m < k) (n i j : ℕ) :
    |slice n k m i j - twin (k-1) i j * retMass 0 n m| * (a^i*b^j) ≤
      scaleAt a b ^ (k-1) * costAt a b n m := by
  have ht := weigh_cell ha hb (pairRow^(k-1-m)) (pairRow^m) (ends n m) (pair_constant m) i j
  have hs : k-1-m+m = k-1 := Nat.sub_add_cancel (by omega)
  rw [← pow_add,hs,pair_cell] at ht
  have h := div_le_div_of_nonneg_right ht (show 0 ≤ (n+3:ℝ)^(m+1) by positivity)
  rw [step_cost ha hb,hs] at h
  rw [slice,ret_plug,zero_eval,← mul_div_assoc,mul_comm (twin _ _ _),
      ← sub_div,abs_div,abs_of_nonneg (show 0 ≤ (n+3:ℝ)^(m+1) by positivity),div_mul_eq_mul_div]
  exact h

theorem weighted_error (ha : 0 ≤ a) (hb : 0 ≤ b) (n k i j : ℕ) :
    |loss n k i j - mainTerm n k i j| * (a^i*b^j) ≤
      scaleAt a b ^ (k-1) * ∑ m ∈ Finset.range k, costAt a b n m := by
  rw [delta_eq]
  refine le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)) ?_
  rw [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_le_sum fun m hm => slice_error ha hb (Finset.mem_range.mp hm) n i j

end
end Theory.KitaevPauli.Ring.QuadraticCounts
