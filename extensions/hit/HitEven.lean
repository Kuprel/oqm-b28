import HitEstimate

/-!
# Any failure of a geometric bound persists at all sufficiently large even lengths
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Hit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}

theorem law_pair_sq (ha : α ∈ Ioo (0:ℝ) (1/2)) (n i j : ℕ) :
    law α n (i+j)^2 ≤ law α n (2*i) * law α n (2*j) := by
  have h := ha.1
  apply le_of_mul_le_mul_left _ (pow_pos (by positivity : 0 < (2*α)^2) 2)
  rw [← mul_pow,pow_two ((2*α)^2),mul_mul_mul_comm ((2*α)^2) ((2*α)^2),
    two_mul i,two_mul j,law_pair ha,law_pair ha,law_pair ha]
  simp only [dotProduct,← sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem law_sq (ha : α ∈ Ioo (0:ℝ) (1/2)) (n j : ℕ) :
    law α n j ^ 2 ≤ law α n (2*j) := by
  have h := law_pair_sq ha n 0 j
  rw [zero_add,mul_zero] at h
  exact h.trans (mul_le_of_le_one_left (law_nn ha n _) (law_zero ha n))

theorem next_ratio (ha : α ∈ Ioo (0:ℝ) (1/2))
    (h : y^2 * law α n (2*k) < law α n (2*(k+1))) :
    y^2 * law α n (2*(k+1)) < law α n (2*(k+2)) := by
  have he := law_pair_sq ha n k (k+2)
  rw [show k+(k+2)=2*(k+1) by omega,sq] at he
  have hp := (mul_nonneg (sq_nonneg y) (law_nn ha n _)).trans_lt h
  exact lt_of_mul_lt_mul_left (a := law α n (2*k)) (by
    convert lt_of_lt_of_le (mul_lt_mul_of_pos_right h hp) he using 1
    ring) (law_nn ha _ _)

theorem propagate (ha : α ∈ Ioo (0:ℝ) (1/2))
    (h : y^2 * law α n (2*k) < law α n (2*(k+1)))
    (hv : y^(2*(k+1)) < law α n (2*(k+1))) (hm : k ≤ m) :
    y^(2*(m+1)) < law α n (2*(m+1)) := by
  have he (l : ℕ) (hl : k ≤ l) : y^2 * law α n (2*l) < law α n (2*(l+1)) := by
    induction l,hl using Nat.le_induction with
    | base => exact h
    | succ l _ ih => exact next_ratio ha ih
  induction m,hm using Nat.le_induction with
  | base => exact hv
  | succ m hm ih =>
    refine lt_of_le_of_lt ?_ (he (m+1) (by omega))
    rw [show 2*(m+1+1) = 2+2*(m+1) by omega,pow_add]
    exact mul_le_mul_of_nonneg_left ih.le (sq_nonneg y)

theorem even_tail (ha : α ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) (h : y < rate α n) :
    ∃ m : ℕ, ∀ k ≥ m, y^(2*k) < law α n (2*k) := by
  have he : ∃ j : ℕ, y^(2*j) < law α n (2*j) := by
    by_contra! hh
    apply h.not_ge
    apply rate_le
    refine ⟨hy,fun i => ?_⟩
    apply (pow_le_pow_iff_left₀ (law_nn ha n i) (pow_nonneg hy i) (by decide : 2 ≠ 0)).mp
    rw [← pow_mul,mul_comm i 2]
    exact (law_sq ha n i).trans (hh i)
  let j := Nat.find he
  have hv : y^(2*j) < law α n (2*j) := Nat.find_spec he
  have hl : ∀ i < j, law α n (2*i) ≤ y^(2*i) :=
    fun i hi => le_of_not_gt (Nat.find_min he hi)
  have hj : j ≠ 0 := by
    intro hh
    rw [hh,mul_zero,pow_zero] at hv
    exact (law_zero ha n).not_gt hv
  obtain ⟨l,heq⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [heq] at hv hl
  have hu : y^2 * law α n (2*l) < law α n (2*(l+1)) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hl l (by omega)) (sq_nonneg y)) ?_
    rw [← pow_add,show 2+2*l=2*(l+1) by omega]
    exact hv
  refine ⟨l+1,?_⟩
  rintro (_|k) hk
  · omega
  exact propagate ha hu hv (by omega)

end
end Theory.KitaevPauli.Ring.Hit
