import RenewalCriteria

/-!
# Length cutoffs for the Galerkin argument

The taper has height at most one and slope at most the reciprocal
of the number of included lengths. Taking that number to be a square
avoids a square root in the estimates for the charge.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Galerkin
open Filter Topology Lengths Finset
noncomputable section

def J (j : ℕ) : ℝ := j+1
def depth (j : ℕ) : ℕ := (j+1)^2
def Short (j : ℕ) (u : Series) : Prop := ∀ w, depth j ≤ w.length → u w = 0
def ramp (j n : ℕ) : ℝ := max 0 (1 - (n : ℝ)/(J j)^2)
def trim (j : ℕ) (u : Series) : Series := fun w => ramp j w.length * u w

variable {r c : ℝ} {u v : Series} {j : ℕ}

theorem J_one (j : ℕ) : 1 ≤ J j := by unfold J; simp

theorem J_pos (j : ℕ) : 0 < J j := lt_of_lt_of_le (by norm_num) (J_one j)

theorem J_infty : Tendsto J atTop atTop := by
  apply tendsto_atTop_mono (fun n : ℕ => (show (n : ℝ) ≤ J n by unfold J; linarith))
  exact tendsto_natCast_atTop_atTop

theorem inv_limit (a : ℝ) : Tendsto (fun j => a / J j) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop J_infty

theorem sq_limit (a : ℝ) : Tendsto (fun j => a / J j^2) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp J_infty)

theorem ramp_nonneg (j n : ℕ) : 0 ≤ ramp j n := le_max_left _ _

theorem ramp_le (j n : ℕ) : ramp j n ≤ 1 :=
  max_le (by norm_num) (sub_le_self _ (by positivity))

theorem ramp_zero (j n : ℕ) (h : depth j ≤ n) : ramp j n = 0 := by
  have hp := J_pos j
  apply max_eq_left
  rw [sub_nonpos, le_div_iff₀ (by positivity), one_mul, J]
  exact_mod_cast h

theorem trim_short (j : ℕ) (u : Series) : Short j (trim j u) := by
  intro w hw
  simp [trim, ramp_zero j _ hw]

theorem trim_add (j : ℕ) (u v : Series) : trim j (u+v) = trim j u + trim j v := by
  funext w
  simp [trim, _root_.mul_add]

theorem trim_grade (j : ℕ) (u : Series) : grade (trim j u) = trim j (grade u) := by
  funext w
  simp [grade, trim, mul_left_comm]

theorem trim_odd (j : ℕ) (hu : grade u = -u) : grade (trim j u) = -trim j u := by
  rw [trim_grade, hu]
  funext w
  simp [trim]

theorem trim_step (j : ℕ) (hu : Step u) : Step (trim j u) :=
  ⟨by rw [trim_grade, hu.even], by simp [trim, hu.empty]⟩

theorem trim_bound (j : ℕ) (hb : AtMost r c u) : AtMost r c (trim j u) := by
  apply AtMost.of_words hb.nonneg
  intro W
  apply le_trans _ (hb.words W)
  refine sum_le_sum fun w _ => ?_
  unfold point trim
  rw [mul_left_comm, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (ramp_nonneg _ _) (ramp_le _ _))

theorem trim_limit (j : ℕ) {U : ℕ → Series} (h : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun k => trim j (U k)) atTop (𝓝 (trim j u)) := by
  exact tendsto_pi_nhds.mpr fun w => tendsto_const_nhds.mul (tendsto_pi_nhds.mp h w)

theorem trim_along {U : ℕ → Series} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (h : Tendsto U atTop (𝓝 u)) : Tendsto (fun k => trim (φ k) (U k)) atTop (𝓝 u) := by
  refine tendsto_pi_nhds.mpr fun w => ?_
  have hr : Tendsto (fun k => ramp (φ k) w.length) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (0:ℝ)) :
      Tendsto _ atTop _).max (tendsto_const_nhds (x := (1:ℝ)) |>.sub
        ((sq_limit w.length).comp hφ))
    simpa [ramp, Function.comp_def] using hh
  simpa only [trim, one_mul] using hr.mul (tendsto_pi_nhds.mp h w)

theorem Short.weighted (h : Short j u) (r : ℝ) : Weighted r u := by
  apply summable_of_ne_finset_zero (s := range (depth j))
  intro n hn
  have h0 : layer n u = 0 := by
    funext v
    exact h _ (by rw [word_length]; simpa using hn)
  simp [size, mass, h0]

theorem ball_limit {U : ℕ → Series} {b : ℕ → ℝ}
    (hu : Tendsto U atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 c))
    (h : ∀ j, AtMost r (b j) (U j)) : AtMost r c u := by
  refine ⟨ge_of_tendsto hb (Eventually.of_forall fun j => (h j).nonneg), fun s => ?_⟩
  have hc : Continuous fun V : Series => ∑ n ∈ s, (r^n * size n V)^2 := by
    exact continuous_finsetSum _ fun n _ => (continuous_const.mul (continuous_size n)).pow 2
  exact le_of_tendsto_of_tendsto ((hc.tendsto u).comp hu) (hb.pow 2)
    (Eventually.of_forall fun j => (h j).bound s)

theorem ball_zero (hr : 1 < r) (h : AtMost r 0 u) : u = 0 := by
  funext w
  exact abs_nonpos_iff.mp (h.coeff hr w)

end
end Theory.KitaevCut.Renewal.Galerkin
