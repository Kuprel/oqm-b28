import EscapeDrop

/-! Sum over the cuts to dominate the singleton indicator by a bounded weight. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Escape
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

def weight (u : Config n) := ∑ b, score b u

theorem weight_nn (u : Config n) : 0 ≤ weight u :=
  Finset.sum_nonneg fun b _ => (score_pos b u).le

theorem dominates (u : Config n) : singles n u ≤ weight u := by
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases he : point b = u
  · subst u
    rw [ite_eq_left rfl, score, front_point, pos,sub_self,Fin.val_zero,pow_zero]
  · rw [ite_eq_right he]
    exact (score_pos _ _).le

theorem weight_le (u : Config n) : weight u ≤ 10 := by
  obtain ⟨i,hi,he⟩ := rightmost 0 u
  calc
    _ ≤ ∑ b, (9/10 : ℝ)^pos b i := by
      refine Finset.sum_le_sum fun b _ => ?_
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (before b u i hi)
    _ = ∑ j : Site n, (9/10 : ℝ)^j.val :=
      Equiv.sum_comp (Equiv.subLeft i) (fun j => (9/10 : ℝ)^j.val)
    _ = ∑ j ∈ Finset.range (n+3), (9/10 : ℝ)^j :=
      Fin.sum_univ_eq_sum_range (fun j => (9/10 : ℝ)^j) (n+3)
    _ ≤ 10 := by
      have h : 0 ≤ (9/10:ℝ)^(n+3) := by positivity
      linarith [geom_sum_mul (9/10:ℝ) (n+3)]

theorem weight_drift (u : Config n) :
    (∑ j, weight (go u j)) ≤ ((n+3:ℝ)-1/20)*weight u + 2*(n+3:ℝ)^2*(9/10:ℝ)^n := by
  unfold weight
  rw [Finset.sum_comm]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun b _ => drift_total b u)
  rw [Finset.sum_add_distrib,← Finset.mul_sum, Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at h
  push_cast at h
  linarith

end
end Theory.KitaevPauli.Ring.Escape
