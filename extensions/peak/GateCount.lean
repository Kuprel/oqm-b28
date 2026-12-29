import GateNoise
import DepthLayout

/-!
The two bits of a flip have indices k and k+1. When bit k-1 is
occupied, no empty run through that bit can occur on either side
of the flip. This leaves at most two possible starting positions.
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

theorem occupied_zero {x S k r : ℕ} (a : S ≤ k) (b : k < S+r)
    (h : x.testBit k = true) : emp S r x = 0 := by
  unfold emp
  refine ite_eq_right ?_
  intro hc
  have t := congrArg (fun z => Nat.testBit z (k-S)) hc
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_testBit,
    decide_eq_true (show k-S < r by omega), Bool.true_and] at t
  rw [show k-S+S = k by omega, h] at t
  contradiction

theorem few_occupied {n S nr r k x : ℕ} (hS : 2 ≤ S) (_hk : k ≠ 0)
    (hb : x.testBit (k-1) = true) :
    ∑ p ∈ range nr, |emp (S+p) r x - emp (S+p) r (x ^^^ msk n k)| ≤ 2 := by
  have h : ∀ p ∈ range nr, |emp (S+p) r x - emp (S+p) r (x ^^^ msk n k)| ≤
      if k ≤ S+p ∧ S+p ≤ k+1 then 1 else 0 := by
    intro p _
    split_ifs with c
    · rw [abs_le]
      constructor <;> linarith [emp0 (S+p) r x, emp1 (S+p) r x,
        emp0 (S+p) r (x ^^^ msk n k), emp1 (S+p) r (x ^^^ msk n k)]
    · by_cases hit : S+p ≤ k+1 ∧ k+1 ≤ S+p+r
      · have hb' : (x ^^^ msk n k).testBit (k-1) = true := by
          rw [Nat.testBit_xor, hb, msk_bit (by omega), Bool.xor_false]
        rw [occupied_zero (by omega) (by omega) hb, occupied_zero (by omega) (by omega) hb']
        simp
      · have t := emp_same (n := n) (lo := S+p-2) (r := r) (k := k) (by omega) x
        rw [show S+p-2+2 = S+p by omega] at t
        rw [t, sub_self, abs_zero]
  refine (sum_le_sum h).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hc : ((range nr).filter fun p => k ≤ S+p ∧ S+p ≤ k+1).card ≤ (range 2).card := by
    refine card_le_card_of_injOn (fun p => S+p-k) (fun p hp => ?_) fun p hp q hq h => ?_
    · have := (mem_filter.1 hp).2
      simp only [coe_range, Set.mem_Iio]
      omega
    · have h1 := (mem_filter.1 hp).2
      have h2 := (mem_filter.1 hq).2
      simp only at h
      omega
  rw [card_range] at hc
  exact_mod_cast hc

theorem gate_weight {n S nr r k x : ℕ} {e : ℝ} (hS : 2 ≤ S) (hr : r = 12)
    (he : 0 < e) (ha : 0 < gateScale e) :
    (2*(1+e-sl x k)) * (∑ p ∈ range nr, |emp (S+p) r x - emp (S+p) r (x ^^^ msk n k)|) ≤
      13*gateScale e * (2*(gateWeight e-sl x k)) := by
  subst r
  have h : gateScale e * gateWeight e = gateScale e + e := by
    unfold gateWeight
    field_simp
  by_cases hs : sl x k = 1
  · rw [hs]
    refine (mul_le_mul_of_nonneg_left (few (r := 12) hS x) (by linarith)).trans ?_
    push_cast
    linarith
  · have hk : k ≠ 0 := by rintro rfl; simp [sl] at hs
    have hb : x.testBit (k-1) = true := by
      cases t : x.testBit (k-1) <;> simp_all [sl, sgnb]
    have hm : sl x k = -1 := by simp [sl, hk, sgnb, hb]
    rw [hm]
    refine (mul_le_mul_of_nonneg_left (few_occupied hS hk hb) (by linarith)).trans ?_
    have w : 26 * gateScale e = 4 - 11*e := by unfold gateScale; ring
    linarith

end
end Theory.KitaevCut.Window
