import InsetGainCharts

/-!
# The block realization in the two certified bases
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Gain.Joint
open Guard Matrix
noncomputable section

variable {J : Joint} {L K : Proposal} (h : Accepted J.w.s J.n L) (g : Accepted J.v.s J.m K)

def model := difference (actual h Storage.eps) (actual g (J.v.weight J.m))

theorem resolved : (model (J := J) h g).Ends := pair_ends (h.ends _) (g.ends _)

theorem works {r : ℝ} (hr : 1 < r) (hs : r ≤ 1.0125) :
    (model (J := J) h g).Stable r :=
  pair_stable (by linarith) hs (stable (h.stable _ _ _).contract) (stable (g.stable _ _ _).contract)

theorem represented : (model (J := J) h g).W =
    J.w.s.W J.n Storage.eps - J.v.s.W J.m (J.v.weight J.m) := by
  rw [model,pair_series,h.eq_series,g.eq_series]

def charts (hv : J.v.Valid J.m) : Charts (model (J := J) h g) (J.ideal h g) where
  row := readRow h g
  col := readCol h g
  eval := evaluate h g
  nextRow b z := by
    change Fin.append (ZeroRun.position h ((actual h Storage.eps).T b z.1))
      (ZeroRun.position g ((actual g (J.v.weight J.m)).T b z.2)) =
      Fin.append (ZeroRun.position h z.1) (ZeroRun.position g z.2) ᵥ* joinMat _ _
    rw [ZeroRun.transition,ZeroRun.transition,row_join]
  nextCol b l := col_step h g _ _ b l
  a := by
    change Fin.append (ZeroRun.position h (actual h Storage.eps).a)
      (g.basis.equivFun (-(actual g (J.v.weight J.m)).a)) = _
    rw [map_neg]
    change Fin.append (ZeroRun.position h (actual h Storage.eps).a)
      (-ZeroRun.position g (actual g (J.v.weight J.m)).a) = _
    rw [ZeroRun.start,ZeroRun.start,hv.head]
    rfl
  b := by
    change readCol h g ((actual h Storage.eps).b.coprod (actual g (J.v.weight J.m)).b) = _
    rw [col_sum]
    exact congrArg₂ Fin.append (funext (ZeroRun.basis_output h Storage.eps))
      (funext (ZeroRun.basis_output g (J.v.weight J.m)))
  p := by
    change Fin.append (ZeroRun.P h Storage.eps)
      (g.basis.equivFun (-Guard.left g (J.v.weight J.m))) = _
    rw [map_neg]
    rfl
  q := col_sum h g _ _

end
end Theory.KitaevCut.Inset.Machine.Gain.Joint
