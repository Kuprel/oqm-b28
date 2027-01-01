import MovingInverse

/-!
# Convergence at arbitrary sequences of interior mark fractions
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

variable {I : ℕ → ℕ}

def portion (k i : ℕ) := (i:ℝ) / ((2*k:ℕ):ℝ)

def profile (n : ℕ) (x : ℝ) := response (mode n (radiusAt n x))

theorem profile_eq (hn : 0 < n) (ht : 0 < t) :
    profile n (density n t) = response (mode n t) := by
  rw [profile,inverse_at hn ht]

theorem profile_cont (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (profile n) x := by
  have ht := (radius_at hn hx).1
  have hm := (mode_cont hn ht).tendsto.comp (continuous_radius hn hx).tendsto
  have hd : Continuous (fun u : Vec n => u ⬝ᵥ (direction n *ᵥ u)) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have ho : ContinuousAt (odds (n:=n)) (mode n (radiusAt n x)) :=
    single_limit.continuousAt.div (continuous_apply _).continuousAt
      (mode_pos ht n (vac n)).ne'
  have he := (tendsto_const_nhds (x:=(1:ℝ))).sub ((hd.tendsto _).comp hm)
  have hh := (ho.tendsto.comp hm).const_mul (2:ℝ)
  exact he.div hh (mul_pos two_pos (odds_positive hn ht (mode_good ht n))).ne'

theorem offset_zero (hn : 0 < n) (hk : 0 < k) (h : portion k i ∈ Ioo (0:ℝ) 1) :
    Band.offset n (radiusAt n (portion k i)) k i = 0 := by
  rw [Band.offset,(radius_at hn h).2,portion]
  push_cast
  field_simp
  ring

/-- The conditioning count is eventually positive, and the conditional mean excess has
a limit depending only on the limiting fraction. No rate of approach is required. -/
theorem converges (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1)
    (hL : Tendsto L atTop atTop)
    (hi : Tendsto (fun k => portion (L k) (I k)) atTop (𝓝 x)) :
    (∀ᶠ k in atTop, 0 < count n (L k) (I k)) ∧
    Tendsto (fun k => bias n (L k) (I k)) atTop (𝓝 (profile n x)) := by
  let t := radiusAt n x
  have ht : 0 < t := (radius_at hn hx).1
  let U := fun k => radiusAt n (portion (L k) (I k))
  have hT : Tendsto U atTop (𝓝 t) := (continuous_radius hn hx).tendsto.comp hi
  refine conditioning hn ht hT hL ?_ (mode_good ht n)
  filter_upwards [hL.eventually (eventually_gt_atTop 0),hi.eventually (Ioo_mem_nhds hx.1 hx.2)]
    with k hk hi'
  dsimp [U]
  rw [offset_zero hn hk hi',abs_zero]
  exact zero_le_one

end
end Theory.KitaevCut.Moving
