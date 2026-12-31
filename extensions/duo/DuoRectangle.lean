import DuoDeriv

/-!
# Two applications of the mean value theorem
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Duo
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Real

def score (n k : ℕ) (x y : ℝ) :=
  log (sumFree x y n k) - log (sumFree x 0 n k) - log (sumFree y 0 n k)

theorem score_swap (n k : ℕ) (x y : ℝ) : score n k x y = score n k y x := by
  rw [score,score,sumFree_swap x y]
  ring

def logSlope (n k : ℕ) (x y : ℝ) := leftD n k x y / sumFree x y n k

theorem logSlope_deriv (hx : 0 ≤ x) (hy : 0 ≤ y) (n k : ℕ) :
    HasDerivAt (logSlope n k x) (mixed n k x y) y :=
  (both_deriv n k x y).fun_div (right_deriv n k x y) (free_pos hx hy n k).ne'

theorem score_deriv (hx : 0 ≤ x) (hy : 0 ≤ y) (n k : ℕ) :
    HasDerivAt (fun t => score n k t y) (logSlope n k x y - logSlope n k x 0) x :=
  (((left_deriv n k x y).log (free_pos hx hy n k).ne').sub
    ((left_deriv n k x 0).log (free_pos hx le_rfl n k).ne')).sub_const _

theorem across (ht : 0 ≤ t) (hs : t < s) (hy : 0 < y) (n k : ℕ) :
    ∃ u ∈ Ioo t s, ∃ v ∈ Ioo (0:ℝ) y,
      score n k s y - score n k t y = (s-t)*y*mixed n k u v := by
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun r => score n k r y)
    (fun r => logSlope n k r y - logSlope n k r 0) hs
    (fun r hr => (score_deriv (ht.trans hr.1) hy.le n k).continuousAt.continuousWithinAt)
    (fun r hr => score_deriv (ht.trans hr.1.le) hy.le n k)
  have hp := ht.trans hu.1.le
  obtain ⟨v,hv,hf⟩ := exists_hasDerivAt_eq_slope (logSlope n k u) (mixed n k u) hy
    (fun r hr => (logSlope_deriv hp hr.1 n k).continuousAt.continuousWithinAt)
    (fun r hr => logSlope_deriv hp hr.1.le n k)
  refine ⟨u,hu,v,hv,?_⟩
  rw [sub_zero,he] at hf
  rw [hf]
  have h := sub_pos.mpr hs
  field_simp

theorem diagonal (ht : 0 < t) (hs : t < s) (n k : ℕ) :
    ∃ u ∈ Ioo t s, ∃ v ∈ Ioo (0:ℝ) s,
      score n k s s - score n k t t ≤ (s^2-t^2)*mixed n k u v := by
  obtain ⟨u,hu,v,hv,h⟩ := across ht.le hs (ht.trans hs) n k
  obtain ⟨i,hi,j,hj,g⟩ := across ht.le hs ht n k
  rw [score_swap n k s t] at g
  rcases le_total (mixed n k i j) (mixed n k u v) with e|e
  · refine ⟨u,hu,v,hv,?_⟩
    linarith only [g,h,mul_le_mul_of_nonneg_left e
      (mul_nonneg (sub_nonneg.mpr hs.le) ht.le)]
  · refine ⟨i,hi,j,⟨hj.1,hj.2.trans hs⟩,?_⟩
    linarith only [g,h,mul_le_mul_of_nonneg_left e
      (mul_nonneg (sub_nonneg.mpr hs.le) (ht.trans hs).le)]

end
end Theory.KitaevPauli.Ring.Duo
