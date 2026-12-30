import RenewalTruncate

/-!
# A finite first moment for the change in word length

The endpoint estimates below are qualitative. They use the supremum
of the weighted layer norms and need no specific value for either
constant.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Transfer
open Galerkin Newton Finset Filter Topology
noncomputable section

variable {p q r : ℝ} {u : Series} {F : Series → Series}

theorem moment_of_control (hp : 1 < p) (hr : p < r) (hq : r < q)
    (h : Control p F) (g : Control q F) (hl : LinearOn r F) :
    ∃ D, Moment r D F := by
  obtain ⟨k,D,hn,hs,ha⟩ := transfers hp hr hq h g
  refine ⟨D,hl,k,hn,hs,?_⟩
  intro v hv m
  have r0 : 0 ≤ r := by linarith
  have hc : Continuous (fun f => levelNorm r f m) :=
    continuous_const.mul (continuous_size m)
  have ht := hc.continuousAt.tendsto.comp (truncation hp hr h hl hv)
  obtain ⟨K,hk⟩ := hv.bounded
  have hh := (weaker hn hs).dot (level_nonneg r0 _) hk.within m
  apply le_of_tendsto ht
  apply Eventually.of_forall
  intro j
  simp only [Function.comp_apply,(hl.head r0 v (range j)).2]
  apply le_trans _ (hh.sum_le_tsum (range j) (fun n _ =>
    mul_nonneg (hn m n) (level_nonneg r0 v n)))
  unfold levelNorm
  apply le_trans (mul_le_mul_of_nonneg_left (size_sum _ _ _) (pow_nonneg r0 _))
  rw [Finset.mul_sum]
  exact sum_le_sum fun n _ => ha v m n

theorem moment_between {s : ℝ} (hr : 1 < r) (hs : r < s)
    (h : ∀ t, 1 < t → t < s → Control t F) (hl : LinearOn r F) :
    ∃ D, Moment r D F := by
  obtain ⟨p,hp,pr⟩ := exists_between hr
  obtain ⟨q,rq,hq⟩ := exists_between hs
  exact moment_of_control hp pr rq (h p hp (pr.trans hs)) (h q (hr.trans rq) hq) hl

end
end Theory.KitaevCut.Renewal.Transfer
