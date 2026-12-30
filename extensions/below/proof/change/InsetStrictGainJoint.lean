import InsetStrictGainCharts

/-!
# The block realization in the two certified bases
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.StrictGain.Joint
open Guard Matrix
noncomputable section

variable {J : Joint} {L K : Proposal} (h : Accepted J.w.s J.n L) (g : Accepted J.v.s J.m K)

def model := difference (actual h StrictStorage.eps) (actual g (J.v.weight J.m))

theorem resolved : (model (J := J) h g).Ends := pair_ends (h.ends _) (g.ends _)

theorem works {r : ℝ} (hr : 1 < r) (hs : r ≤ 1.0125) :
    (model (J := J) h g).Stable r :=
  pair_stable (by linarith) hs (stable (h.stable _ _ _).contract) (stable (g.stable _ _ _).contract)

theorem represented : (model (J := J) h g).W =
    J.w.s.W J.n StrictStorage.eps - J.v.s.W J.m (J.v.weight J.m) := by
  rw [model,pair_series,h.eq_series,g.eq_series]

def charts (hv : J.v.Valid J.m) : Charts (model (J := J) h g) (J.ideal h g) where
  row := readRow h g
  col := readCol h g
  eval := evaluate h g
  nextRow b z := by
    change Fin.append (StrictRun.position h ((actual h StrictStorage.eps).T b z.1))
      (StrictRun.position g ((actual g (J.v.weight J.m)).T b z.2)) =
      Fin.append (StrictRun.position h z.1) (StrictRun.position g z.2) ᵥ* joinMat _ _
    rw [StrictRun.transition,StrictRun.transition,row_join]
  nextCol b l := col_step h g _ _ b l
  a := by
    change Fin.append (StrictRun.position h (actual h StrictStorage.eps).a)
      (g.basis.equivFun (-(actual g (J.v.weight J.m)).a)) = _
    rw [map_neg]
    change Fin.append (StrictRun.position h (actual h StrictStorage.eps).a)
      (-StrictRun.position g (actual g (J.v.weight J.m)).a) = _
    rw [StrictRun.start,StrictRun.start,hv.head]
    rfl
  b := by
    change readCol h g ((actual h StrictStorage.eps).b.coprod (actual g (J.v.weight J.m)).b) = _
    rw [col_sum]
    exact congrArg₂ Fin.append (funext (StrictRun.basis_output h StrictStorage.eps))
      (funext (StrictRun.basis_output g (J.v.weight J.m)))
  p := by
    change Fin.append (StrictRun.P h StrictStorage.eps)
      (g.basis.equivFun (-Guard.left g (J.v.weight J.m))) = _
    rw [map_neg]
    rfl
  q := col_sum h g _ _

end
end Theory.KitaevCut.Inset.Machine.StrictGain.Joint
