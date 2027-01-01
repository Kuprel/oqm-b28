import MovingBounds

/-!
# Uniform control of the two polynomials near a fixed radius
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Moving
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

theorem arcs_near (hn : 0 < n) (hp : 0 < p) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ᶠ t in 𝓝 p, ∀ k : ℕ,
      Arc (chosenEmpty n k) (chosenSingle n k) t c (M*(growth n t)^(2*k)) k ∧
      Arc (bothStarts n k) 0 t c (M*(growth n t)^(2*k)) k := by
  obtain ⟨c,R,B,hc,hR,hB,h⟩ := handles_near hn hp
  let x := fun t => mode n t (vac n)*singleSum (mode n t)
  have hx : 0 ≤ x p := mul_nonneg (mode_pos hp n _).le
    (singles_nonnegative (mode_good hp n).nonneg)
  let F := fun t => max (B*x t) (R^2*x t)
  have hf : ContinuousAt x p := (tendsto_pi_nhds.mp (mode_cont hn hp) (vac n)).mul
    (single_limit.continuousAt.comp (mode_cont hn hp))
  have hF : ContinuousAt F p :=
    (continuousAt_const.mul hf).max (continuousAt_const.mul hf)
  let M := F p + 1
  have hM : 0 < M := by unfold M F; positivity
  have hl : F p < M := lt_add_one _
  refine ⟨c,M,hc,hM,?_⟩
  filter_upwards [h,hF.eventually (ge_mem_nhds hl),Ioi_mem_nhds hp] with t he htop ht k
  change max (B*x t) (R^2*x t) ≤ M at htop
  change 0 < t at ht
  have hG := growth_pos ht n
  constructor
  · intro θ hθ
    obtain ⟨hr,_,_,hh⟩ := he k θ hθ
    refine ⟨hr,(difference ht hh).trans ?_⟩
    have hu' : B*x t ≤ M := (le_max_left _ _).trans htop
    have hr₀ : 0 < 1-c*θ^2 := by linarith
    have hh' := mul_le_mul_of_nonneg_right hu'
      (show 0 ≤ (growth n t)^(2*k)*(1-c*θ^2)^k by positivity)
    unfold x at hh'
    linarith only [hh']
  intro θ hθ
  obtain ⟨hr,hr',hh,_⟩ := he k θ hθ
  rw [map_zero,sub_zero]
  refine ⟨hr,(pairs ht hh).trans ?_⟩
  have hu' : R^2*x t ≤ M := (le_max_right _ _).trans htop
  have hr₀ : 0 < 1-c*θ^2 := by linarith
  have hj := mul_le_of_le_one_right (pow_pos hr₀ k).le (show (1-c*θ^2)^k ≤ 1 from pow_le_one₀ hr₀.le hr')
  have hh' := mul_le_mul hu' hj (by positivity) hM.le
  have hq' := mul_le_mul_of_nonneg_right hh' (pow_pos hG (2*k)).le
  unfold x at hq'
  linarith only [hq']

end
end Theory.KitaevCut.Moving
