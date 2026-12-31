import HingeDegree

/-!
# A one-sided sign change comparison in the original integers
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Hinge
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Polynomial

def leftCount (n k i : ℕ) := (Polynomial.X * straight n k).coeff i
def rightCount (n k i : ℕ) := (crossed n k).coeff i

def Pivot (n k m : ℕ) : Prop :=
  (∀ i < m, i ≤ 2*k+1 → leftCount n k i ≤ rightCount n k i) ∧
  (∀ i ≥ m, i ≤ 2*k+1 → rightCount n k i ≤ leftCount n k i)

def Once (n k : ℕ) := ∃ m ≤ 2*k+1, Pivot n k m

def balance (n k i : ℕ) := (leftCount n k i:ℝ) - rightCount n k i

theorem signal_sum (t : ℝ) (n k : ℕ) :
    signal t (vector t n k) = ∑ i ∈ range (2*k+2), balance n k i*t^i := by
  rw [← put_signal]
  change eval₂ (Nat.castRingHom ℝ) t _ - eval₂ (Nat.castRingHom ℝ) t _ = _
  rw [eval₂_eq_sum_range' _ (degree n k),
    eval₂_eq_sum_range' _ (show (crossed n k).natDegree < 2*k+2 from
      (crossed_degree n k).trans_lt (by omega)),← Finset.sum_sub_distrib]
  simp only [balance,leftCount,rightCount,sub_mul,Nat.coe_castRingHom]

theorem Pivot.order (h : Pivot n k m) (ht : 0 < t) (hr : t < r) :
    r^m * signal t (vector t n k) ≤ t^m * signal r (vector r n k) := by
  rw [signal_sum,signal_sum,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have he := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [mul_left_comm,mul_left_comm (t^m)]
  rcases lt_or_ge i m with hl|hl
  · have hb : balance n k i ≤ 0 :=
      sub_nonpos.mpr (by exact_mod_cast h.1 i hl he)
    exact mul_le_mul_of_nonpos_left (by
      rw [mul_comm _ (r^i),mul_comm (r^m)]
      simpa only [mul_comm] using pair_order ht hr hl.le) hb
  have hb : 0 ≤ balance n k i := sub_nonneg.mpr (by exact_mod_cast h.2 i hl he)
  apply mul_le_mul_of_nonneg_left _ hb
  rw [mul_comm (r^m)]
  exact pair_order ht hr hl

theorem Once.sign (h : Once n k) (ht : 0 < t) (hr : t < r)
    (hp : 0 < signal t (vector t n k)) : 0 < signal r (vector r n k) := by
  obtain ⟨m,_,hm⟩ := h
  have h1 := (mul_pos (pow_pos (ht.trans hr) m) hp).trans_le (hm.order ht hr)
  exact pos_of_mul_pos_right h1 (pow_pos ht m).le

end
end Theory.KitaevCut.Hinge
