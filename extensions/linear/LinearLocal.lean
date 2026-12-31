import LinearSpread

/-!
# Paying for all local terms with the same positive vector
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.LinearPass
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Reach
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {x y u : Vec n}

theorem first_sum (x : Vec n) (a : Cube n) :
    ∑ i ∈ range n, bit i x a = spread x a - x a := by
  rw [spread_apply,sum_range_succ,extra_bit _ (le_refl n),add_sub_cancel_right]

theorem second_sum (x : Vec n) (a : Cube n) :
    ∑ i ∈ range n, bit (i+1) x a = spread x a - bit 0 x a := by
  rw [spread_apply,sum_range_succ',add_sub_cancel_right]

theorem third_sum (x : Vec n) (a : Cube n) :
    ∑ i ∈ range n, bit (i+2) x a = spread x a - bit 0 x a + x a - bit 1 x a := by
  have e := Finset.sum_range_succ' (fun j => bit (j+1) x a) n
  rw [sum_range_succ,second_sum,extra_bit x (by omega : n ≤ n+1)] at e
  exact eq_sub_of_add_eq e.symm

theorem first_three (hx : 0 ≤ x) (a : Cube n) :
    (∑ i ∈ range n, bit i x a) + (∑ i ∈ range n, bit (i+1) x a) +
     (∑ i ∈ range n, bit (i+2) x a) ≤ 3*spread x a := by
  rw [first_sum,second_sum,third_sum]
  have h0 : 0 ≤ bit 0 x a := bit_pos _ hx _
  have h1 : 0 ≤ bit 1 x a := bit_pos _ hx _
  linarith only [h0,h1]

theorem triple (hx : 0 ≤ x) (hK : Bounded x K) (a : Cube n) :
    (∑ i ∈ range n, bit i (pair (i+1) x) a) ≤ K*spread x a := by
  calc
    _ ≤ ∑ i ∈ range n, K*bit i x a := by
      apply sum_le_sum
      intro i _
      have h := bit_mono i (hK.2 (i+1))
      rw [bit_smul] at h
      exact h a
    _ ≤ K*spread x a := by
      rw [← Finset.mul_sum,first_sum]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (hx _)) (zero_le_one.trans hK.1)

theorem local_le (hx : 0 ≤ x) (hK : Bounded x K) (a : Cube n) :
    localSum x a ≤ 4*K*spread x a := by
  rw [localSum,Finset.sum_apply]
  have h (i : ℕ) : 0 ≤ four i x := by
    unfold four
    exact add_nonneg (add_nonneg (add_nonneg (bit_pos _ hx)
      (bit_pos _ (pair_pos _ hx))) (bit_pos _ hx)) (bit_pos _ hx)
  apply (sum_le_sum (s:=range n) (g:=fun i => four i x a)
    (fun i _ => choose_le i (h i) a)).trans
  simp only [four,Pi.add_apply,sum_add_distrib]
  have hp : 0 ≤ spread x a := spread_pos hx _
  linarith only [first_three hx a,triple hx hK a,mul_le_mul_of_nonneg_right hK.1 hp]

theorem spread_drift (ht : 0 < t) (ht' : t ≤ 1) (hx : 0 ≤ x) (hK : Bounded x K) :
    drift (walk n t) *ᵥ x ≤ (40*K) • spread x := by
  intro a
  apply (le_abs_self _).trans
  apply (drift_abs ht hx a).trans
  have h := bit_le_spread hx n a
  rw [extra_bit _ le_rfl] at h
  have e := add_le_add h (bit_le_spread hx 0 a)
  have hp : 0 ≤ spread x a := spread_pos hx _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [local_le hx hK a,mul_le_mul_of_nonneg_left e ht.le,
    mul_le_mul_of_nonneg_right (ht'.trans hK.1) hp]

end
end Theory.KitaevCut.LinearPass
