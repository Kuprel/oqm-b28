import LinearCountPeak

/-!
# Integrating the sum of shifted kernels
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

variable {S : Finset ℕ}

theorem total (hrs : r < s) (hc : 0 < c) (hk : 0 < k) (hM : 0 < M)
    (v : ℕ → ℝ) (h : ∀ x ∈ Icc r s,
      1/(2*M) ≤ ∑ i ∈ S, (M / Real.sqrt k) * PairDecay.kernel c k (x-v i)) :
    (k:ℝ) ≤ (2*M^2*π/((s-r)*Real.sqrt c)) * (S.card:ℝ) := by
  let f := fun i : ℕ => fun x => (M / Real.sqrt k) * PairDecay.kernel c k (x-v i)
  have hf : ∀ i, Continuous (f i) := fun i =>
    continuous_const.mul ((continuous_kernel c k).comp (continuous_id.sub continuous_const))
  have hg : Continuous (fun x => ∑ i ∈ S, f i x) :=
    continuous_finsetSum _ fun i _ => hf i
  have hb := intervalIntegral.integral_mono_on hrs.le
    (f:=fun _ => 1/(2*M)) (g:=fun x => ∑ i ∈ S, f i x) (μ:=volume)
    (intervalIntegrable_const) (hg.intervalIntegrable _ _) h
  have hi : ∀ i ∈ S, IntervalIntegrable (f i) volume r s :=
    fun i _ => (hf i).intervalIntegrable r s
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_finsetSum hi] at hb
  have hu : ∀ i : ℕ, (∫ x in r..s, f i x) ≤ M * π / (Real.sqrt c * (k:ℝ)) := by
    intro i
    unfold f
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right]
    refine (mul_le_mul_of_nonneg_left (integral_kernel hc hk (r-v i) (s-v i))
      (by positivity : 0 ≤ M / Real.sqrt k)).trans_eq ?_
    rw [div_mul_div_comm,show Real.sqrt k * (Real.sqrt c * Real.sqrt k) =
      Real.sqrt c * (k:ℝ) by rw [mul_left_comm,Real.mul_self_sqrt (by positivity)]]
  have h0 := hb.trans (Finset.sum_le_sum (fun i (_ : i ∈ S) => hu i))
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀
    (by positivity) (by positivity)] at h0
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos (sub_pos.mpr hrs) (by positivity))]
  linarith only [h0]

theorem prod_mem (hr : 0 < r) (hx : x ∈ Icc r s) (hy : y ∈ Icc r s) :
    x*y ∈ Icc (r^2) (s^2) := by
  rw [_root_.sq,_root_.sq]
  exact ⟨mul_le_mul hx.1 hy.1 hr.le (hr.le.trans hx.1),
    mul_le_mul hx.2 hy.2 (hr.le.trans hy.1) ((hr.le.trans hx.1).trans hx.2)⟩

theorem proportional (hn : 0 < n) (ha : 0 < a) (hab : a < b) (hM : 0 < M) :
    ∃ B : ℕ, ∀ (k : ℕ) (S : Finset ℕ), 0 < k →
      (∀ t ∈ Icc a b, Limited n k M t) →
      (∀ t ∈ Icc a b, 1/(2*M) ≤ ∑ i ∈ S, share n k i t) →
      k ≤ B * S.card := by
  obtain ⟨r,s,hr,hrs,har,hsb⟩ := squares ha hab
  obtain ⟨δ,hδ,hc⟩ := curvature hn ha b (ha.trans hab)
  obtain ⟨B,hB⟩ := exists_nat_ge (2*M^2*π/((s-r)*Real.sqrt δ))
  refine ⟨B,fun k S hk h1 h2 => ?_⟩
  choose v hv hv' using fun i => peak hn hr hrs k i
  have hs : ∀ x ∈ Icc r s, x^2 ∈ Icc a b := by
    intro x hx
    exact ⟨har.le.trans (pow_le_pow_left₀ hr.le hx.1 2),
      (pow_le_pow_left₀ (hr.le.trans hx.1) hx.2 2).trans hsb.le⟩
  suffices (k:ℝ) ≤ (B:ℝ) * S.card by exact_mod_cast this
  refine le_trans (total hrs hδ hk hM v ?_)
    (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))
  intro x hx
  refine (h2 _ (hs x hx)).trans (Finset.sum_le_sum (fun i _ => ?_))
  have hp := hr.trans_le hx.1
  have hq := hr.trans_le (hv i).1
  have ht := prod_mem hr hx (hv i)
  have hu := prod_mem hr hx hx
  rw [← _root_.sq] at hu
  have he := hc x (v i) hp hq (har.trans_le ht.1) (ht.2.trans hsb.le)
  apply (near_peak hp hq hδ he (hv' i _ hu) (hv' i _ ht)).trans
  apply mul_le_mul_of_nonneg_right
    (share_bound hk (sq_pos_of_pos hq) (h1 _ (hs _ (hv i))) i)
  unfold PairDecay.kernel
  positivity

end
end Theory.KitaevCut.LinearCount
