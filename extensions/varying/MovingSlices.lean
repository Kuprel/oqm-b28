import MovingPowers

/-!
# Comparing late insertions with the fixed real walk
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

theorem steps_limit (hn : 0 < n) (ht : 0 < t) (hT : Tendsto T atTop (𝓝 t))
    (hL : Tendsto L atTop atTop) (y : ℝ) (l : ℕ) :
    Tendsto (fun k => track n (T k) (angle y (L k)) (L k-l)) atTop
      (𝓝 ((gauss n t y:ℂ) • leadVec n t)) := by
  have h := act_limit (centered hn ht hT hL y l) (tendsto_const_nhds (x:=(1 : CVec n)))
  simp_rw [track_eq,leadVec]
  rwa [smul_mulVec] at h

theorem slot_along (hn : 0 < n) (ht : 0 < t) (hT : Tendsto T atTop (𝓝 t))
    (hL : Tendsto L atTop atTop) (y : ℝ) (l : ℕ) :
    Tendsto (fun k => slot n (T k) (angle y (L k)) l (L k)) atTop
      (𝓝 ((gauss n t y:ℂ) • nearVec n t l)) := by
  have hv := enter_limit hn ht hT hL y
  have hu := frequency_limit hn ht hT hL y
  have h := act_limit (hu.pow l) (act_limit hv (steps_limit hn ht hT hL y (l+1)))
  rw [mulVec_smul,mulVec_smul] at h
  exact h

theorem strip_along (hn : 0 < n) (ht : 0 < t) (hT : Tendsto T atTop (𝓝 t))
    (hL : Tendsto L atTop atTop) (y : ℝ) (l : ℕ) :
    Tendsto (fun k => slice n (T k) (angle y (L k)) l (L k) - slice n (T k) (angle y (L k)) (l+1) (L k)) atTop
      (𝓝 ((gauss n t y:ℂ)^2 • wedge (leadVec n t) (nearVec n t l))) := by
  have h := wedge_limit (steps_limit hn ht hT hL y 0) (slot_along hn ht hT hL y l)
  rw [wedge_scale] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop l)] with k hk
  rw [strip _ _ _ hk,Nat.sub_zero]

theorem tail_along (hn : 0 < n) (ht : 0 < t) (hT : Tendsto T atTop (𝓝 t))
    (hL : Tendsto L atTop atTop) (y : ℝ) :
    Small (fun l k => slice n (T k) (angle y (L k)) l (L k)) := by
  obtain ⟨M,hM⟩ := wedge_near hn ht
  have hU := frequency_limit hn ht hT hL y
  rw [freq_zero] at hU
  apply small_push (M:=M) hU (base_limit ht n) (fun _ _ => base_kills _ _ _ _)
  intro l
  have ha : Tendsto (fun k => |angle y (L k)|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((angle_cont y).comp hL).abs
  filter_upwards [ha.eventually (ge_mem_nhds Real.pi_pos),hT.eventually hM] with k hk hm
  exact hm _ _ hk

theorem wedges_along (hn : 0 < n) (ht : 0 < t) (hT : Tendsto T atTop (𝓝 t))
    (hL : Tendsto L atTop atTop) (y : ℝ) :
    Tendsto (fun k => wedge (track n (T k) (angle y (L k)) (L k)) (tagged n (T k) (angle y (L k)) (L k)) -
        (gauss n t y:ℂ)^2 • wedge (track n t 0 k) (tagged n t 0 k))
      atTop (𝓝 0) := by
  let f := (gauss n t y:ℂ)^2
  have h := small_sub (tail_along hn ht hT hL y) (small_scale (small_slice hn ht 0) f)
  have he (l : ℕ) := (strip_along hn ht hT hL y l).sub ((strip_limit ht n 0 l).const_smul f)
  have hd : ∀ l, Tendsto (fun k =>
      (slice n (T k) (angle y (L k)) l (L k) - f • slice n t (angle 0 k) l k) -
      (slice n (T k) (angle y (L k)) (l+1) (L k) - f • slice n t (angle 0 k) (l+1) k)) atTop (𝓝 0) := by
    intro l
    have hh := he l
    simp only [gauss_zero,Complex.ofReal_one,one_pow,one_smul,smul_sub,f,sub_self] at hh
    refine hh.congr' (Eventually.of_forall fun k => ?_)
    exact sub_sub_sub_comm _ _ _ _
  have hh := finish h hd
  simp only [angle_zero,slice_zero] at hh
  exact hh

end
end Theory.KitaevCut.Moving
