import SaddleSlice

/-!
# The Gaussian factor survives subtraction of the two marked counts
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Saddle
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {x y w d g M : ℝ} {l : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {u v : Vec n} {θ : ℝ}

def leadVec (n : ℕ) (t : ℝ) := base n t *ᵥ (1 : CVec n)

def nearVec (n : ℕ) (t : ℝ) (l : ℕ) :=
  frequency n t 0 ^ l *ᵥ enter n t 0 *ᵥ leadVec n t

theorem track_limit (ht : 0 < t) (n : ℕ) (y : ℝ) (l : ℕ) :
    Tendsto (fun k => track n t (angle y k) (k-l)) atTop
      (𝓝 ((gauss n t y:ℂ) • leadVec n t)) := by
  have h := act_limit (centered_powers ht n y l) (tendsto_const_nhds (x:=(1 : CVec n)))
  simp_rw [track_eq,leadVec]
  rwa [smul_mulVec] at h

theorem slot_limit (ht : 0 < t) (n : ℕ) (y : ℝ) (l : ℕ) :
    Tendsto (fun k => slot n t (angle y k) l k) atTop
      (𝓝 ((gauss n t y:ℂ) • nearVec n t l)) := by
  have hv := ((enter_cont n t).tendsto 0).comp (angle_cont y)
  have hu := ((freq_cont n t).tendsto 0).comp (angle_cont y)
  have h := act_limit (hu.pow l) (act_limit hv (track_limit ht n y (l+1)))
  rw [mulVec_smul,mulVec_smul] at h
  exact h

theorem strip_limit (ht : 0 < t) (n : ℕ) (y : ℝ) (l : ℕ) :
    Tendsto (fun k => slice n t (angle y k) l k - slice n t (angle y k) (l+1) k) atTop
      (𝓝 ((gauss n t y:ℂ)^2 • wedge (leadVec n t) (nearVec n t l))) := by
  have h := wedge_limit (track_limit ht n y 0) (slot_limit ht n y l)
  rw [wedge_scale] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop l] with k hk
  rw [strip _ _ _ hk,Nat.sub_zero]

theorem gauss_zero (n : ℕ) (t : ℝ) : gauss n t 0 = 1 := by simp [gauss]
theorem angle_zero (k : ℕ) : angle 0 k = 0 := by simp [angle]

theorem compare_wedge (hn : 0 < n) (ht : 0 < t) (y : ℝ) :
    Tendsto (fun k => wedge (track n t (angle y k) k) (tagged n t (angle y k) k) -
        (gauss n t y:ℂ)^2 • wedge (track n t 0 k) (tagged n t 0 k))
      atTop (𝓝 0) := by
  let f := (gauss n t y:ℂ)^2
  have h := small_sub (small_slice hn ht y) (small_scale (small_slice hn ht 0) f)
  have he (l : ℕ) := (strip_limit ht n y l).sub ((strip_limit ht n 0 l).const_smul f)
  have hd : ∀ l, Tendsto (fun k =>
      (slice n t (angle y k) l k - f • slice n t (angle 0 k) l k) -
      (slice n t (angle y k) (l+1) k - f • slice n t (angle 0 k) (l+1) k)) atTop (𝓝 0) := by
    intro l
    have hh := he l
    simp only [gauss_zero,Complex.ofReal_one,one_pow,one_smul,smul_sub,f,sub_self] at hh
    refine hh.congr' (Eventually.of_forall fun k => ?_)
    exact sub_sub_sub_comm _ _ _ _
  have hh := finish h hd
  simp only [angle_zero,slice_zero] at hh
  exact hh

end
end Theory.KitaevCut.Saddle
