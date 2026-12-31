import CrowdingMarks

/-!
# Extracting an individual coefficient from a large excess
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Crowding
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {u v : Vec n} {x y w d g M : ℝ}

open Polynomial

variable {l : ℕ}

def Sized (n k l : ℕ) (t : ℝ) : Prop :=
  (growth n t)^(2*k) ≤ (k:ℝ) * put t (bothStarts n k) ∧
  put t (bothStarts n k) ≤ (k:ℝ) * (growth n t)^(2*k) ∧
  ((l:ℝ)+1) * put t (bothStarts n k) ≤ put t (chosenEmpty n k) - put t (chosenSingle n k)

def Heavy (n k i : ℕ) (t : ℝ) : Prop :=
  (growth n t)^(2*k) ≤ ((k:ℝ)*(2*k+1)) * (((chosenEmpty n k).coeff i:ℝ) * t^i)

theorem heavy (ht : 0 < t) (h : Sized n k l t) :
    ∃ i ≤ 2*k, Loss n k l i ∧ Heavy n k i t := by
  obtain ⟨h1,_,h2⟩ := h
  have hp := pow_pos (growth_pos ht n) (2*k)
  by_contra! he
  let B := chosenEmpty n k
  let A := chosenSingle n k
  let Z := bothStarts n k
  have hw : ∑ i ∈ range (2*k+1), (k:ℝ)*(2*k+1) *
        (((B.coeff i:ℝ) - (A.coeff i:ℝ) - (l:ℝ)*Z.coeff i) * t^i) <
      ∑ _i ∈ range (2*k+1), (growth n t)^(2*k) := by
    apply Finset.sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases hl : Loss n k l i
    · refine lt_of_le_of_lt ?_ (not_le.mp (he i hi' hl))
      gcongr
      exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
    have hc : B.coeff i ≤ A.coeff i + l * Z.coeff i := not_lt.mp hl
    have hr := Nat.cast_le (α:=ℝ) |>.mpr hc
    push_cast at hr
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hr]) (by positivity))) hp
  rw [← Finset.mul_sum,sum_const,card_range,nsmul_eq_mul] at hw
  have hv : ∑ i ∈ range (2*k+1),
      (((B.coeff i:ℝ) - (A.coeff i:ℝ) - (l:ℝ)*Z.coeff i) * t^i) =
      put t B - put t A - l * put t Z := by
    change _ = eval₂ (Nat.castRingHom ℝ) t B - eval₂ (Nat.castRingHom ℝ) t A -
      l * eval₂ (Nat.castRingHom ℝ) t Z
    rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (empty_degree n k)),
      eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (single_degree n k)),
      eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (pairs_degree n k)),
      Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Nat.coe_castRingHom]
    ring
  rw [hv] at hw
  push_cast at hw
  have hz : put t Z ≤ put t B - put t A - l * put t Z := by
    change _ ≤ put t B - put t A at h2
    change ((l:ℝ)+1) * put t Z ≤ _ at h2
    linarith only [h2]
  change _ ≤ (k:ℝ) * put t Z at h1
  linarith only [hw,mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)))
      (by positivity : 0 ≤ 2*(k:ℝ)+1)]

end
end Theory.KitaevCut.Crowding
