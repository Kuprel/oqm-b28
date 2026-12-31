import HitTriple

/-!
# A lower bound on the excursion rate without taking a maximum
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Hit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}

theorem coordinate (ha : α ∈ Ioo (0:ℝ) (1/2)) (u : Config n) (k : ℕ) :
    inside α n k u ≤ 2*α * rate α n ^ k := by
  have he := (rate_mem ha n).1
  have hp := ha.1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq (rate α n ^ k),← pow_add,sq (inside _ _ _ _)]
  have hh := mul_le_mul_of_nonneg_left ((rate_mem ha n).2 (k+k)) (sq_nonneg (2*α))
  rw [law_pair ha] at hh
  exact le_trans (Finset.single_le_sum (f := fun i => inside α n k i * inside α n k i)
    (fun i _ => mul_self_nonneg _) (Finset.mem_univ u)) hh

theorem hold_le (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    hold α n ≤ rate α n := by
  by_contra! he
  let i : Fin (n+3) := 0
  have hx := (rate_mem ha n).1
  have hp := hx.trans_lt he
  have h : ∀ k : ℕ, hold α n ^ k * inside α n 0 (triple i) ≤ inside α n k (triple i) := by
    intro k
    induction k with
    | zero => rw [pow_zero,one_mul]
    | succ k ih =>
      rw [inside_next,triple_mask,pow_succ',mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left ih hp.le) (stay ha _ (inside_nn ha n _))
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hx hp.le)
    (div_lt_one hp |>.mpr he)).const_mul (2*α)
  have ht : inside α n 0 (triple i) ≤ 2*α*0 := by
    apply ge_of_tendsto hlim
    refine Eventually.of_forall fun k => ?_
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hp _),mul_comm]
    exact (h k).trans (coordinate ha _ _)
  rw [mul_zero] at ht
  exact (enter ha i).not_ge ht

theorem rate_finite (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    root α n - rate α n ≤ 2*α / Real.sqrt ((n+3:ℕ):ℝ) + 3/((n+3:ℕ):ℝ) := by
  have ha' := ha.1
  have h0 : root α n - estimate α n ≤ 2*α / Real.sqrt ((n+3:ℕ):ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,Real.sq_sqrt (by positivity)]
    exact estimate_bound ha n
  have h1 : estimate α n ≤ rate α n + 3/((n+3:ℕ):ℝ) := by
    refine max_le ?_ (le_add_of_nonneg_right (by positivity))
    apply le_trans _ (add_le_add_left (hold_le ha n) (3/((n+3:ℕ):ℝ)))
    unfold hold
    rw [← add_div,le_div_iff₀ (by positivity)]
    push_cast
    nlinarith [sq_nonneg (1-2*α)]
  linarith only [h0,h1]

end
end Theory.KitaevPauli.Ring.Hit
