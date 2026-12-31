import LinearCountMass

/-!
# One coefficient is concentrated near its maximizing coupling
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

theorem multiply (hx : 0 < x) (hy : 0 < y)
    (hd : 0 ≤ d) (hb : (1+d) * (growth n (x*y))^2 ≤
      growth n (x^2) * growth n (y^2)) (k i : ℕ) :
    share n k i (x^2) * share n k i (y^2) * (1+d)^(2*k) ≤
      (share n k i (x*y))^2 := by
  have hu := growth_pos (sq_pos_of_pos hx) n
  have hv := growth_pos (sq_pos_of_pos hy) n
  have hw := growth_pos (mul_pos hx hy) n
  have he : PairDecay.amplitude (chosenEmpty n k) (chosenSingle n k) i (x^2) *
      PairDecay.amplitude (chosenEmpty n k) (chosenSingle n k) i (y^2) =
      (PairDecay.amplitude (chosenEmpty n k) (chosenSingle n k) i (x*y))^2 := by
    unfold PairDecay.amplitude
    rw [mul_pow x y,pow_right_comm x,pow_right_comm y]
    ring
  unfold share
  rw [div_mul_div_comm,he,div_mul_eq_mul_div,div_pow,div_le_div_iff₀
    (by positivity) (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [pow_right_comm (growth n (x*y)),← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hb _

theorem near_peak (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (hb : (1+c*(y-x)^2) * (growth n (x*y))^2 ≤ growth n (x^2) * growth n (y^2))
    (h1 : share n k i (x^2) ≤ share n k i (y^2))
    (h2 : share n k i (x*y) ≤ share n k i (y^2)) :
    share n k i (x^2) ≤ share n k i (y^2) * PairDecay.kernel c k (x-y) := by
  have h0 := share_nonneg n k i (sq_pos_of_pos hx)
  rcases (h0.trans h1).eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact h1.trans_eq h.symm
  have hd : 0 ≤ c*(y-x)^2 := by positivity
  have he := (multiply hx hy hd hb k i).trans
    (pow_le_pow_left₀ (share_nonneg n k i (mul_pos hx hy)) h2 2)
  rw [kernel_eq hc.le, ← div_eq_mul_inv,sub_sq_comm x y,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ h
  rw [mul_right_comm]
  refine le_trans ?_ (he.trans_eq (_root_.sq _))
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg h0 h.le)
  exact (scalar_majorant hd k).trans (pow_le_pow_right₀ (by linarith) (by omega))

theorem share_cont (hn : 0 < n) (hr : 0 < r) (s : ℝ) (k i : ℕ) :
    ContinuousOn (share n k i) (Icc r s) := by
  intro t ht
  have hp := hr.trans_le ht.1
  have hu : ContinuousAt (PairDecay.amplitude (chosenEmpty n k) (chosenSingle n k) i) t := by
    unfold PairDecay.amplitude
    fun_prop
  exact (hu.div ((growth_cont hn hp).pow _) (pow_pos (growth_pos hp n) _).ne').continuousWithinAt

theorem peak (hn : 0 < n) (hr : 0 < r) (hrs : r < s) (k i : ℕ) :
    ∃ y ∈ Icc r s, ∀ t ∈ Icc (r^2) (s^2), share n k i t ≤ share n k i (y^2) := by
  have hv := pow_le_pow_left₀ hr.le hrs.le 2
  obtain ⟨t,ht,h⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hv)
    (share_cont hn (sq_pos_of_pos hr) (s^2) k i)
  have ht' := (sq_nonneg _).trans ht.1
  refine ⟨Real.sqrt t,⟨(Real.le_sqrt hr.le ht').mpr ht.1,
    (Real.sqrt_le_iff.mpr ⟨(hr.trans hrs).le,ht.2⟩)⟩,fun u hu => ?_⟩
  rw [Real.sq_sqrt ht']
  exact h hu

end
end Theory.KitaevCut.LinearCount
