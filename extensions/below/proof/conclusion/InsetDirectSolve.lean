import InsetDirectDual

/-!
# The two remaining even estimates suffice for the point theorem

The top solve uses the odd lower bound directly. It has no odd
auxiliary derivative, no finite output penalty and no odd Gram test.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
namespace Theory.KitaevCut.Inset.Machine.Odd
open Ends Galerkin Transfer Bank KitaevLimit Set
noncomputable section

theorem solve {e r N : ℝ} {W : Series} {b : Row} {H V : Transfer.Symbol}
    (h : Tree.End e r W b H V) (hO : OddForm r 0 b H.act)
    (ht : 1 < r) (ha : Ready b N) (he : e ∈ Icc (0:ℝ) 1)
    (hp : grade W = W) (hm : Margin r W) (hw : Weighted r W) : SolvesAt e r N W := by
  have a := (h.boundary ht he hm).endpoint ht hm
  obtain ⟨_,hf⟩ := a.changes
  obtain ⟨_,hs⟩ := (Transfer.Symbol.regular h.terms ht).moment ht
  exact onto ht hp hw a.action.toTests (linear_growth ht he hf) (a.even ht ha)
    (hs.locality (by linarith)) (Galerkin.odd ht ha.positive le_rfl hO)

theorem at_point {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Machine.Model E} {e R K N B : ℝ} {a b : Row} {A U H V : Transfer.Symbol}
    (s : Inset.Window.Budget e R a b K N B) (h0 : M.Seed e 1.0125)
    (ht : M.Test e 1.0125 R) (ha : Tree.End e 1.01175 M.W a A U)
    (hb : Tree.End e 1.0125 M.W b H V) (ho : OddForm 1.0125 0 b H.act)
    (hs : Newton.SplitBounds e B) : HasSolution e := by
  have he : e ∈ Icc (0:ℝ) 1 := ⟨s.pos.le,s.small⟩
  have hw : Margin 1.0125 M.W := h0.contract.margin (by norm_num)
  have hl : Margin 1.01175 M.W := hw.below (by norm_num)
  have p := (ha.boundary (by norm_num) he hl).endpoint (by norm_num) hl
  have q := (hb.boundary (by norm_num) he hw).endpoint (by norm_num) hw
  have h := solve hb ho (by norm_num) s.upper he h0.even hw h0.contract.weighted
  exact Newton.Window.solve ⟨M.W,h0.even,h0.empty,h0.contract.weighted,ht.bound (by norm_num),
    p.lower (by norm_num) s.lower,q.lower (by norm_num) s.upper,h,hs⟩
    s.one s.bottom s.order s.run s.start

end
end Theory.KitaevCut.Inset.Machine.Odd
