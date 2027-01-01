import BoxRiseRemove

/-!
# The diagonal contribution of one exceptional row
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.BoxRise
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo Filter Boxes PathGap
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

def rises (n i : ℕ) : Prop := ¬ Ratio n i (i+1)

def count (n j : ℕ) : ℕ := by
  classical
  exact ((Finset.range j).filter (rises n)).card

def cost (n j : ℕ) : ℕ := ((2 * trials n)^2)^count n j

theorem half (n : ℕ) : width n ≤ trials n / 2 := by
  have h := Nat.div_mul_le_self (2*(trials n+1)) 25
  unfold width
  omega

theorem count_mono (n : ℕ) (h : i ≤ j) : count n i ≤ count n j := by
  classical
  exact Finset.card_le_card (Finset.monotone_filter_left _ (Finset.range_mono h))

theorem count_next (h : rises n i) : count n (i+1) = count n i + 1 := by
  classical
  unfold count
  rw [Finset.range_add_one,Finset.filter_insert,ite_eq_left h,Finset.card_insert_of_notMem]
  simp

theorem length_pos (n : ℕ) : 0 < 2 * trials n := by
  unfold trials steps
  positivity

theorem cost_mono (n : ℕ) (h : i ≤ j) : cost n i ≤ cost n j :=
  Nat.pow_le_pow_right (pow_pos (length_pos n) _) (count_mono n h)

theorem cost_pos (n j : ℕ) : 0 < cost n j :=
  pow_pos (pow_pos (length_pos n) _) _

theorem one_step (h : i < width n) :
    cost n i * ((trials n).choose i ^ 2 * entry n (trials n) (i+1) (i+1)) ≤
    cost n (i+1) * ((trials n).choose (i+1) ^ 2 * entry n (trials n) i i) := by
  by_cases he : Ratio n i (i+1)
  · exact Nat.mul_le_mul (cost_mono n (Nat.le_succ i)) he
  have hc := Nat.choose_le_succ_of_lt_half_left (h.trans_le (half n))
  have hd : cost n (i+1) = cost n i * (2*trials n)^2 := by
    unfold cost
    rw [count_next he,pow_succ]
  rw [hd]
  apply le_trans (Nat.mul_le_mul_left (cost n i)
    (Nat.mul_le_mul (Nat.pow_le_pow_left hc 2) (both n (trials n) i)))
  exact (by ring : _ = cost n i * (2*trials n)^2 *
    ((trials n).choose (i+1) ^ 2 * entry n (trials n) i i)).le

theorem crossing (hi : i ≤ j) (hj : j ≤ width n) :
    (cost n i * (trials n).choose i ^ 2) * entry n (trials n) j j ≤
    entry n (trials n) i i * (cost n j * (trials n).choose j ^ 2) := by
  induction j,hi using Nat.le_induction with
  | base => exact (mul_comm _ _).le
  | succ j _ ih =>
    have h := half n
    apply glue (ih (by omega)) _ (inside n (by omega : j+j ≤ trials n))
    rw [mul_comm (entry n _ j j),mul_assoc,mul_assoc]
    exact one_step hj

theorem diagonal (hi : i ≤ j) (hj : j ≤ width n) :
    (trials n).choose i ^ 2 * entry n (trials n) j j ≤
    cost n (width n) * ((trials n).choose j ^ 2 * entry n (trials n) i i) := by
  have h := crossing hi hj
  rw [mul_assoc,mul_comm (entry n _ i i),mul_assoc] at h
  exact (Nat.le_mul_of_pos_left _ (cost_pos n i)).trans
    (h.trans (Nat.mul_le_mul_right _ (cost_mono n hj)))

end
end Theory.KitaevPauli.Ring.BoxRise
