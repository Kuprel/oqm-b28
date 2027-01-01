import OddsCounts

/-!
# The one-step quotient converges along every sequence of interior shares
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Odds
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band Moving
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

variable {I : ℕ → ℕ}

theorem factor_gt (hn : 0 < k) (ht : 0 < t) (n i : ℕ) :
    0 < factor n k i t := by
  have hg := growth_pos ht n
  unfold factor
  positivity

theorem converges (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1)
    (hL : Tendsto L atTop atTop)
    (hi : Tendsto (fun k => share (L k) (I k)) atTop (𝓝 x)) :
    (∀ᶠ k in atTop, 0 < nextHome n (L k) (I k)) ∧
    Tendsto (fun k => quotient n (L k) (I k)) atTop (𝓝 (1 + chosen n x)) := by
  let t := radiusAt n x
  have ht : 0 < t := (radius_at hn hx).1
  let F := fun k => radiusAt n (share (L k) (I k))
  have hT : Tendsto F atTop (𝓝 t) := (continuous_radius hn hx).tendsto.comp hi
  have hI : ∀ᶠ k in atTop, (L k:ℝ)*density n (F k) = (I k:ℝ) := by
    filter_upwards [hL.eventually (eventually_gt_atTop 0),hi.eventually (Ioo_mem_nhds hx.1 hx.2)]
      with k hk hi'
    rw [show density n (F k) = share (L k) (I k) from (radius_at hn hi').2,share,
      mul_div_cancel₀ _ (by positivity)]
  obtain ⟨z,hz,hd,hn'⟩ := limits hn ht hT hL hI
  have hp : ∀ᶠ k in atTop, 0 < factor n (L k) (I k+1) (F k) := by
    filter_upwards [hL.eventually (eventually_gt_atTop 0),hT.eventually (Ioi_mem_nhds ht)]
      with k hk hk'
    exact factor_gt hk hk' _ _
  constructor
  · filter_upwards [hp,hd.eventually (Ioi_mem_nhds hz)] with k hk hk'
    have he : 0 < (nextHome n (L k) (I k):ℝ) := pos_of_mul_pos_right hk' hk.le
    exact_mod_cast he
  have he := hn'.div hd hz.ne'
  rw [mul_div_cancel_right₀ _ hz.ne'] at he
  refine he.congr' ?_
  filter_upwards [hp] with k hk
  rw [Pi.div_apply,mul_div_mul_left _ _ hk.ne']
  rfl

theorem chosen_cont (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (fun y => 1 + chosen n y) x := by
  have ht := (radius_at hn hx).1
  obtain ⟨a,ha,ha'⟩ := exists_between ht
  obtain ⟨b,hb⟩ := exists_gt (radiusAt n x)
  have hh := (cont hn ha b).continuousAt (Icc_mem_nhds ha' hb)
  exact continuousAt_const.add (hh.comp (continuous_radius hn hx))

end
end Theory.KitaevCut.Odds
