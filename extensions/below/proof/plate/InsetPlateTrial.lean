import InsetPlateGram

/-!
# Dual estimate for one lifted triple

The only linear equations on the lift used here are its restriction
to the central triple and its first section equation.
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix Ends.Basis Machine.Iron
noncomputable section

structure Trial (I J H N : Type) where
  W : N → Matrix H (Extra J) ℝ
  P : N → Matrix H J ℝ
  M : N → Matrix I (Extra J) ℝ

namespace Trial
variable {I J H N : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype N]
    [DecidableEq H] [DecidableEq J]
    (w : Trial I J H N) (l : Basis H) (b : Basis J) (R : Matrix I H ℝ)
    (D : Matrix H H ℝ) (Q : Matrix (Extra J) (Extra J) ℝ)
    (G : N → Matrix H (Extra J) ℝ) (C : N → Matrix I (Extra J) ℝ)

def response (t : N) := D*w.W t*shortened Q
def error (t : N) := station l b R (w.P t) (w.M t) (G t) (w.response D Q t)
def result := (2:ℝ) • paired w.M C - paired w.W (w.response D Q)

theorem blend_error (a : N → ℝ) :
    blend a (w.error l b R D Q G) =
      station l b R (blend a w.P) (blend a w.M) (blend a G)
        (D*blend a w.W*shortened Q) := by
  unfold error station backMap response
  simp only [blend_sub,blend_add,blend_scale,blend_mul,mul_blend]

theorem apply (X : Matrix H (Extra J) ℝ) (a : N → ℝ)
    (hc : R * X = blend a C)
    (hz : relation l b X = 0) (hx : Sector l.tag (extraTag b) 1 X)
    (hn : Fintype.card N ≤ 1024) (hm : Fintype.card H * Fintype.card (Extra J) ≤ 32768)
    (hd : Safely D) (hq : (shortened Q).PosSemidef)
    (he : precise l.tag (extraTag b) (w.error l b R D Q G)) :
    score a (w.result D Q C) - 1/2^41 * coeffNorm a ≤ loadTerm D Q (blend a G) X := by
  have h1 := pay_total he hx hn hm a
  rw [blend_error] at h1
  have h2 := trial_cost hd hq X (blend a w.W)
  have h3 := station_rule (blend a w.P) (blend a w.M) (blend a G)
    (D*blend a w.W*shortened Q) X (blend a C) hz hc
  rw [result,score_sub,score_smul,paired_score,paired_score,loadTerm]
  have hw : blend a (w.response D Q) = D*blend a w.W*shortened Q := by
    unfold response
    simp only [blend_mul,mul_blend]
  rw [hw,inner_comm (blend a w.W)]
  linarith only [h1,h2,h3]

end Trial
end
end Theory.KitaevCut.Inset.Ends.Line
