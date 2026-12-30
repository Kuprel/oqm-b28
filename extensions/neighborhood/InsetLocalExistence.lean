import InsetLocalWindow
import InsetExactEven

/-!
# Openness at a point certified with strict scalar inequalities
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace Theory.KitaevCut.Inset.Neighborhood
open Ends Galerkin Transfer Filter Topology Finset Matrix
noncomputable section

variable {r e t : ℝ} {p q a b u : Series} {n : ℕ}

open Set KitaevLimit

theorem model_pair {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {m : Ends.Model I J} (h : m.Complete)
    (ho : opposite m.data.a.tag (tensors m.Y m.data.base)) (hr : 1 < r) :
    StablePair r (m.action r).act := by
  obtain ⟨M,hm,hp⟩ := uniform_charge hr h.left h.a h.b
    (tensors_sym h.first h.second) ho m.correction
  exact ⟨M,hm,hp⟩

theorem around {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Machine.Model E} {R K N : ℝ} {c d : Row} {A U H V : Transfer.Symbol}
    (s : Inset.Window.Budget e R c d K N 2.415) (h0 : M.Seed e 1.0125)
    (ht : M.Test e 1.0125 R) (ha : Tree.End e 1.01175 M.W c A U)
    (hb : Tree.End e 1.0125 M.W d H V) (ho : OddForm 1.0125 0 d H.act)
    (pa : StablePair 1.01175 A.act) (pb : StablePair 1.0125 H.act)
    (he : e ∈ Ioo (0.08:ℝ) 0.13) (sc : Strict c K) (sd : Strict d N)
    (sr : K*N*2.415*32*R < 0.268) :
    ∀ᶠ t : ℝ in 𝓝 0, HasSolution (e+t) := by
  have h1 : e ∈ Icc (0:ℝ) 1 := ⟨s.pos.le,s.small⟩
  have hw : Margin 1.0125 M.W := h0.contract.margin (by norm_num)
  have hl : Margin 1.01175 M.W := hw.below (by norm_num)
  have p := (ha.boundary (by norm_num) h1 hl).endpoint (by norm_num) hl
  have q := (hb.boundary (by norm_num) h1 hw).endpoint (by norm_num) hw
  have hp := endpoints p pa (by norm_num) hl (direction_margin _) s.lower sc
  have hq := endpoints q pb (by norm_num) hw (direction_margin _) s.upper sd
  have hR := residual_near hw h1 (ht.bound (by norm_num)) sr
  filter_upwards [hp,hq,hR,range_near he] with t ap aq ar ax
  obtain ⟨_,hA,ep,_⟩ := ap
  obtain ⟨_,hB,eq,hO⟩ := aq
  obtain ⟨_,hr,hbnd⟩ := ar
  have hE : e+t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ax.1],by linarith [ax.2]⟩
  have hev := direction_even h0.even t
  have hwt := restrict_margin (hw.line (direction_margin _) (by norm_num) t) (by norm_num)
  have h := upper_solve eq (by norm_num) hB hE hev hwt (hO ho)
    ((Transfer.Symbol.regular hb.terms (by norm_num)).moment (by norm_num))
  exact Newton.Window.solve ⟨_,hev,direction_empty h0.empty t,hwt,hr,
    ep.lower (by norm_num) hA,eq.lower (by norm_num) hB,h,Inset.Joint.split_bounds ax⟩
    s.one s.bottom s.order s.run hbnd

end
end Theory.KitaevCut.Inset.Neighborhood
