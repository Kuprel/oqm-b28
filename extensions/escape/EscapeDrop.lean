import EscapeRun

/-! Sum the local estimates and include the two sites at the cut. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Escape
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

theorem drift (b : Site n) (u : Config n) (hc : front b u ≤ n) :
    (∑ j, score b (go u j)) ≤ ((n+3:ℝ)-1/20)*score b u := by
  obtain ⟨i,hi,he⟩ := rightmost b u
  have ht := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => decrease b i hi he hc j)
  have hc1 : (∑ j, credit b u i (j+1)) = ∑ j, credit b u i j :=
    Equiv.sum_comp (Equiv.addRight (1 : Site n)) (credit b u i)
  have hc2 : (∑ j, if i = j+1+1 then 7/50*score b u else 0) = 7/50*score b u := by
    have hs := Equiv.sum_comp (Equiv.addRight (1 : Site n))
      (fun j => if i = j+1 then 7/50*score b u else 0)
    have hs' := Equiv.sum_comp (Equiv.addRight (1 : Site n))
      (fun j => if i = j then 7/50*score b u else 0)
    exact (hs.trans hs').trans (by simp)
  simp only [Finset.sum_add_distrib] at ht
  rw [hc1,hc2] at ht
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at ht
  push_cast at ht
  linarith

theorem drift_total (b : Site n) (u : Config n) :
    (∑ j, score b (go u j)) ≤ ((n+3:ℝ)-1/20)*score b u + (n+3:ℝ)*2*(9/10:ℝ)^n := by
  by_cases hc : front b u ≤ n
  · exact (drift b u hc).trans (le_add_of_nonneg_right (by positivity))
  have hr (j : Site n) : score b (go u j) ≤ 2 * (9/10:ℝ)^n := by
    have h0 := retract b j u
    have he : score b (go u j) * (9/10) ≤ (9/10:ℝ)^n := by
      rw [score,←pow_succ]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [score_pos b (go u j)]
  have ht := Finset.sum_le_card_nsmul Finset.univ _ _ (fun j _ => hr j)
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  push_cast at ht
  have ha := score_pos b u
  have hb : (0:ℝ) ≤ (n+3:ℝ)-1/20 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  linarith [mul_nonneg hb ha.le]

end
end Theory.KitaevPauli.Ring.Escape
