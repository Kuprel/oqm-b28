import LinearCountWindow

/-!
# Confining the excess to indices in the prescribed range
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.LinearCount
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
open Polynomial MeasureTheory

variable {x y w d g M : ℝ} {l : ℕ}

open scoped Classical

def share (n k i : ℕ) (t : ℝ) :=
  PairDecay.amplitude (chosenEmpty n k) (chosenSingle n k) i t / (growth n t)^(2*k)

def term (n k l i : ℕ) (t : ℝ) :=
  ((((chosenEmpty n k).coeff i:ℝ) - (chosenSingle n k).coeff i -
    (l:ℝ)*(bothStarts n k).coeff i) * t^i)

theorem expansion (n k l : ℕ) (t : ℝ) :
    ∑ i ∈ range (2*k+1), term n k l i t = surplus n k l t := by
  let B := chosenEmpty n k
  let A := chosenSingle n k
  let Z := bothStarts n k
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
  exact hv

theorem share_nonneg (n k i : ℕ) (ht : 0 < t) : 0 ≤ share n k i t := by
  have hg := growth_pos ht n
  unfold share PairDecay.amplitude
  positivity

theorem share_bound (hn : 0 < k) (ht : 0 < t) (h : Limited n k M t) (i : ℕ) :
    share n k i t ≤ M / Real.sqrt k := by
  rw [le_div_iff₀ (by positivity),mul_comm,share,← mul_div_assoc,
    div_le_iff₀ (pow_pos (growth_pos ht n) _)]
  exact h i

theorem term_bound (ht : 0 < t) (n k l i : ℕ) :
    term n k l i t ≤ PairDecay.amplitude (chosenEmpty n k) (chosenSingle n k) i t := by
  unfold term PairDecay.amplitude
  exact mul_le_mul_of_nonneg_right
    ((sub_le_self _ (by positivity)).trans (le_abs_self _)) (by positivity)

theorem term_nonpos (ht : 0 < t) (hl : ¬Loss n k l i) : term n k l i t ≤ 0 := by
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (not_lt.mp (show
    ¬ ((chosenSingle n k).coeff i + l*(bothStarts n k).coeff i < (chosenEmpty n k).coeff i)
      from hl))
  push_cast at hc
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc]) (by positivity)

theorem term_small (ht : 0 < t) (hh : ¬Heavy n k i t) (l : ℕ) :
    ((k:ℝ)*(2*k+1)) * term n k l i t ≤ (growth n t)^(2*k) := by
  refine le_trans ?_ (not_le.mp hh).le
  unfold term
  gcongr
  exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

theorem point (hk : 0 < k) (ht : 0 < t) (hi : i ≤ 2*k)
    (hf : Heavy n k i t → Cluster.Inside k i a b) :
    term n k (allowance m n) i t / (growth n t)^(2*k) ≤
      (if i ∈ Cluster.restricted n k m a b then share n k i t else 0) +
      1 / ((k:ℝ)*(2*k+1)) := by
  have hp := pow_pos (growth_pos ht n) (2*k)
  have hp' : 0 < (k:ℝ)*(2*k+1) := by positivity
  split_ifs with he
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact div_le_div_of_nonneg_right (term_bound ht _ _ _ _) hp.le
  rw [zero_add,div_le_div_iff₀ hp hp',one_mul,mul_comm]
  by_cases hl : Loss n k (allowance m n) i
  · apply term_small ht
    exact fun h => he (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),hl⟩,hf h⟩)
  exact (mul_nonpos_of_nonneg_of_nonpos hp'.le (term_nonpos ht hl)).trans hp.le

theorem mass (hk : 0 < k) (ht : 0 < t) (hM : 0 < M) (hkM : 2*M ≤ k)
    (hf : ∀ i ≤ 2*k, Heavy n k i t → Cluster.Inside k i a b)
    (h : Control n k (allowance m n) M t) :
    1/(2*M) ≤ ∑ i ∈ Cluster.restricted n k m a b, share n k i t := by
  have hp := pow_pos (growth_pos ht n) (2*k)
  have h0 := Finset.sum_le_sum (s:=range (2*k+1))
    (fun i hi => point (m:=m) hk ht (Nat.le_of_lt_succ (mem_range.mp hi))
      (hf i (Nat.le_of_lt_succ (mem_range.mp hi))))
  have he : (range (2*k+1)).filter (fun i => i ∈ Cluster.restricted n k m a b) =
      Cluster.restricted n k m a b := by
    ext i
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)
  rw [← Finset.sum_div, expansion,Finset.sum_add_distrib,← Finset.sum_filter,
    he, sum_const,card_range,nsmul_eq_mul] at h0
  push_cast at h0
  have hu : 1/M ≤ surplus n k (allowance m n) t / (growth n t)^(2*k) := by
    rw [div_le_div_iff₀ hM hp,one_mul,mul_comm _ M]
    exact h.1
  have h1 : (2*(k:ℝ)+1) * (1 / ((k:ℝ)*(2*k+1))) ≤ 1/(2*M) := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      mul_comm _ (2*M)]
    gcongr
  have h2 : 1/(2*M) + 1/(2*M) = 1/M := by ring
  linarith only [hu,h0,h1,h2]

end
end Theory.KitaevCut.LinearCount
