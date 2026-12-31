import DriftMean

/-!
# An integer test with any fixed allowance per pair
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Drift
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Polynomial

def Loss (n k d i : ℕ) :=
  (chosenSingle n k).coeff i + d*(bothStarts n k).coeff i < (chosenEmpty n k).coeff i

theorem pairs_degree (n k : ℕ) : (bothStarts n k).natDegree ≤ 2*k := by
  rw [bothStarts,two_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add (oneSite_degree _ (half_degree n k))
    (half_degree _ _ _))

theorem detect {d : ℕ} (ht : 0 < t) (h : signal n k d t < 0) :
    ∃ i ≤ 2*k, Loss n k d i := by
  by_contra! he
  apply h.not_ge
  rw [signal]
  change 0 ≤ eval₂ (Nat.castRingHom ℝ) t _ - eval₂ (Nat.castRingHom ℝ) t _ +
    (d:ℝ) * eval₂ (Nat.castRingHom ℝ) t _
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (single_degree n k)),
    eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (empty_degree n k)),
    eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (pairs_degree n k)),
    ← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i hi
  have hh := not_lt.mp (he i (Nat.le_of_lt_succ (mem_range.mp hi)))
  simp only [Nat.coe_castRingHom]
  have hb := (Nat.cast_le (α:=ℝ)).mpr hh
  push_cast at hb
  linarith only [mul_le_mul_of_nonneg_right hb (pow_pos ht i).le]

theorem necessary_integer (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (d : ℕ) :
    ∀ᶠ n in atTop, ∀ᶠ k in atTop, ∃ i ≤ 2*k, Loss n k d i := by
  obtain ⟨x,hx,h⟩ := necessary hp fail
  obtain ⟨b,c,hb,hbc,_,he⟩ := h d (by positivity)
  have h0 := (rootLimit_mem.1.trans_lt hx).trans hb
  filter_upwards [he] with n hn
  exact (hn.2.2 b (left_mem_Icc.mpr hbc.le)).mono fun _ hk => detect h0 hk

theorem single_integer (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (d : ℕ) (test : ∃ᶠ n in atTop, ∃ᶠ k in atTop, ∀ i ≤ 2*k, ¬ Loss n k d i) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra h
  obtain ⟨n,hn,he⟩ := (test.and_eventually (necessary_integer hp h d)).exists
  obtain ⟨k,hk,i,hi,hf⟩ := (hn.and_eventually he).exists
  exact hk i hi hf

end
end Theory.KitaevCut.Drift
