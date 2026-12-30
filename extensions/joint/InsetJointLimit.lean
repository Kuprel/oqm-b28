import InsetJointRectangle

/-!
# The pair bound for arbitrary weighted inputs

Truncate both inputs at the same length, keep the radii fixed and
pass to the limit in each finite sum.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths Filter Topology
noncomputable section

def cut (f : Series) (n : ℕ) : Series := fun w => if w.length < n then f w else 0

variable {s t e a b C : ℝ} {f g : Series} {K : Field}

theorem cut_finite (f : Series) (n : ℕ) : FiniteAt (cut f n) n := by
  intro w hw
  simp [cut,not_lt.mpr hw]

theorem cut_bound (hf : AtMost s a f) (n : ℕ) : AtMost s a (cut f n) := by
  apply AtMost.of_words hf.nonneg
  intro W
  apply le_trans _ (hf.words W)
  refine sum_le_sum fun w _ => ?_
  unfold point cut
  split
  · exact le_rfl
  · simp [sq_nonneg]

theorem cut_limit (f : Series) : Tendsto (cut f) atTop (𝓝 f) := by
  refine tendsto_pi_nhds.mpr fun w => ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop w.length] with j hj
  simp [cut,hj]

theorem coefficient_limit (hs : 1 < s) (ht : 1 < t) (hf : AtMost s a f) (hg : AtMost t b g)
    (e : ℝ) (p : Pair) :
    Tendsto (fun n => coefficient e (cut f n) (cut g n) p) atTop (𝓝 (coefficient e f g p)) := by
  have hx : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  have h1 : Tendsto (fun n => leftRun (cut g n)) atTop (𝓝 (leftRun g)) :=
    run_limit (op := front) (fun _ => continuous_pi fun _ => continuous_apply _)
      (fun k m u => size_front m u k) ht (fun n => (cut_bound hg n).within) (cut_limit g)
  have h2 : Tendsto (fun n => rightRun e (cut f n)) atTop (𝓝 (rightRun e f)) :=
    (tendsto_const_nhds.smul ((continuous_proj.tendsto f).comp (cut_limit f))).add
      (tendsto_const_nhds.smul (run_limit (op := back)
        (fun _ => continuous_pi fun _ => continuous_apply _)
        (fun k m u => size_back m u k) hs (fun n => (cut_bound hf n).within) (cut_limit f)))
  have hu := tendsto_pi_nhds.mp (cut_limit f) p.1
  have hv := tendsto_pi_nhds.mp (cut_limit g) p.2
  exact (((hu.mul (tendsto_pi_nhds.mp h1 p.2)).const_mul e).sub
    ((tendsto_pi_nhds.mp h2 p.1).mul hv)).sub
    ((hu.mul (tendsto_pi_nhds.mp (product_limit hx (cut_limit g)) p.2)).const_mul 2)

theorem Storage.estimate (h : Storage K e C) (hc : 0 ≤ C) : PairEstimate e C := by
  intro s t a b f g hs ht hf hg S
  have hl (p : Pair) :
      Tendsto (fun n => cost e s t (cut f n) (cut g n) p) atTop (𝓝 (cost e s t f g p)) := by
    have hu := coefficient_limit (by linarith [hs.1] : 1 < s) (by linarith [ht.1] : 1 < t) hf hg e p
    exact ((hu.const_mul (s^p.1.length*t^p.2.length)).pow 2).div_const (weight (width p))
  apply le_of_tendsto (tendsto_finsetSum S (fun p _ => hl p))
  exact Eventually.of_forall fun n =>
    h.finite hc hs ht (cut_bound hf n) (cut_bound hg n) (cut_finite f n) (cut_finite g n) S

theorem Storage.products (h : Storage K e C) (hc : 0 ≤ C) (hb : 1.0125^2*C ≤ 2.415^2) :
    Newton.SplitBounds e 2.415 := PairEstimate.products (h.estimate hc) hb

end
end Theory.KitaevCut.Inset.Joint
