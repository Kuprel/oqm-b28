import InsetExactReach
import InsetLightComputed

/-!
# Using the short left realization for the odd lower bound
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace Theory.KitaevCut.Inset.Machine.Odd
open Ends Ends.Project Matrix Galerkin Transfer
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {m : Ends.Model I J} {r : ℝ} {c : Row} {v : Series} {j : ℕ}

theorem direct {F : Matrix (State I) (State I) ℝ}
    (h : m.Complete) (g : Controls m.data.a m.Y F) (hr : r ≠ 0) :
    Gap r (m.left r).act := by
  intro j v hv h0
  have he : coord r v [] = 0 := by simp [coord,h0]
  have ha := g.estimate h.left h.a (weighted_stops hv r) he
  have eq : result m.data.a m.Y (coord r v) = coord r ((m.left r).act v) :=
    (m.left_coord (n := depth j) hv hr).symm
  rw [pair_coord,eq,pair_coord] at ha
  simpa only [coord,List.length_nil,pow_zero,one_mul] using ha

theorem linked_lower (h : m.Linked c) (hr : 1 < r)
    (gy : Gap r (m.left r).act)
    (ey : Rule m.data.a m.Y (-1)) (eu : Rule m.data.b m.data.base 1)
    (hv : Short j v) (ho : grade v = -v) :
    (c.m/4) * amp r v ≤ amp r ((m.action r).act v) := by
  have p : 0 < r := by linarith
  have hp := h.a.margin true
  have hq := h.b.margin false
  have hd : 0 ≤ c.d := h.exact.ge
  have hs : c.m/4 = c.m/4 - c.d := by rw [h.exact,sub_zero]
  rw [hs]
  refine lower hr hd ?_ ?_ ?_ ?_ ?_ ?_ (h.link hr) (h.metric p) gy ?_ (hv.weighted r) ?_
  · exact Transfer.Symbol.regular (mult_decay p hp hq _ _) hr
  · exact Transfer.Symbol.regular (metric_decay p _ hq _) hr
  · exact Transfer.Symbol.regular (left_decay p _ hp _) hr
  · exact mult_sym p.ne' _ _ (tensors_sym h.first h.second) h.sym
  · exact metric_symmetric p.ne' _ h.second
  · exact left_sym p.ne' _ h.first
  · exact left_cut p.ne' h.left ey
  · exact metric_grade p.ne' h.right eu hv ho

theorem linked_form {F : Matrix (State I) (State I) ℝ}
    (h : m.Linked c) (hr : 1 < r)
    (g : Controls m.data.a m.Y F)
    (ey : Rule m.data.a m.Y (-1)) (eu : Rule m.data.b m.data.base 1)
    (hb : c.g ≤ (c.m/4)^2) : OddForm r 0 c (m.action r).act := by
  intro j v hv ho
  refine ⟨0,AtMost.zero _ (by simp),?_⟩
  have gy : Gap r (m.left r).act := direct h.toComplete g (r := r) (by linarith)
  have a := pow_le_pow_left₀ (mul_nonneg (div_nonneg h.min.le (by norm_num)) (amp_nonneg _ _))
    (linked_lower h hr gy ey eu hv ho) 2
  have e (z : Series) : pair r z 0 = 0 := by simp [pair,coord]
  rw [e,zero_add]
  rw [mul_pow] at a
  exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans a

theorem short_controls :
    Controls (Light.l1.basis 26) (Light.l1.weighted 26) (store 26 Light.pieces) :=
  verify (by decide) (by decide) Light.correct

end
end Theory.KitaevCut.Inset.Machine.Odd
