import AccumCount

/-!
# Choosing a mark on either of two paths with specified initial states
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Accum
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Polynomial

def homePair (n k : ℕ) := half n k (vac n) * half n k (vac n)
def chosenSingle (n k : ℕ) := oneSite (pick n k) * half n k (vac n)
def chosenEmpty (n k : ℕ) := oneSite (half n k) * pick n k (vac n)

theorem pick_degree (n k : ℕ) (x : Cube n) : (pick n k x).natDegree ≤ k := by
  induction k generalizing x with
  | zero => simp [pick]
  | succ k ih =>
    rw [pick]
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le ((times_degree _ _ ih _).trans (Nat.le_succ k))
      apply natDegree_mul_le.trans
      rw [natDegree_X,add_comm]
      exact Nat.add_le_add_right (times_degree _ _ ih _) 1
    · apply natDegree_mul_le.trans
      have hb : ((2:ℕ[X]) * Polynomial.X).natDegree ≤ 1 := by
        apply natDegree_mul_le.trans
        simp
      rw [add_comm k]
      exact Nat.add_le_add hb (times_degree _ _ (half_degree n k) _)

theorem oneSite_degree (x : Colors n) (h : ∀ i, (x i).natDegree ≤ k) :
    (oneSite x).natDegree ≤ k := by
  induction n with
  | zero => exact natDegree_zero.le.trans (Nat.zero_le _)
  | succ n ih =>
    change (oneSite (x ∘ Sum.inl) + x (Sum.inr (vac n))).natDegree ≤ _
    exact natDegree_add_le_of_degree_le (ih _ (fun i => h _)) (h _)

theorem home_degree (n k : ℕ) : (homePair n k).natDegree ≤ 2*k := by
  rw [homePair,two_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add (half_degree _ _ _) (half_degree _ _ _))

theorem single_degree (n k : ℕ) : (chosenSingle n k).natDegree ≤ 2*k := by
  rw [chosenSingle,two_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add (oneSite_degree _ (pick_degree n k))
    (half_degree _ _ _))

theorem empty_degree (n k : ℕ) : (chosenEmpty n k).natDegree ≤ 2*k := by
  rw [chosenEmpty,two_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add (oneSite_degree _ (half_degree n k))
    (pick_degree _ _ _))

def Fail (n k d i : ℕ) :=
  2*(d+1)*(chosenSingle n k).coeff i + d*(homePair n k).coeff i <
    2*(d+1)*(chosenEmpty n k).coeff i

def total (n k d : ℕ) (t : ℝ) :=
  2*((d:ℝ)+1) * (put t (chosenSingle n k) - put t (chosenEmpty n k)) +
    d * put t (homePair n k)

theorem fail_of_total {d : ℕ} (ht : 0 < t) (h : total n k d t < 0) :
    ∃ i ≤ 2*k, Fail n k d i := by
  by_contra! he
  apply h.not_ge
  rw [total]
  change 0 ≤ 2*((d:ℝ)+1) * (eval₂ (Nat.castRingHom ℝ) t _ - eval₂ (Nat.castRingHom ℝ) t _) +
    d * eval₂ (Nat.castRingHom ℝ) t _
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (single_degree n k)),
    eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (empty_degree n k)),
    eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (home_degree n k)),
    ← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i hi
  have hh := not_lt.mp (he i (Nat.le_of_lt_succ (mem_range.mp hi)))
  simp only [Nat.coe_castRingHom]
  have hb := (Nat.cast_le (α:=ℝ)).mpr hh
  push_cast at hb
  linarith only [mul_le_mul_of_nonneg_right hb (pow_pos ht i).le]

end
end Theory.KitaevCut.Accum
