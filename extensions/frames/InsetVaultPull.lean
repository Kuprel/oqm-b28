import InsetCrossFactor

/-!
# Pulling storage inequalities back to an invariant list of columns

The port map preserves the empty coordinate and acts separately on the
two children. In particular its rank need not be maximal.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Inset.Ends.Project
open Matrix Ends.Basis
noncomputable section

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
  {b : Basis I} {u : Basis X} {P : Matrix I X ℝ}

omit [Fintype X] [DecidableEq X] in
def portsMap (b : Basis I) (P : Matrix I X ℝ) : Matrix (Extra X) (Extra I) ℝ :=
  Matrix.of fun z w => Sum.elim (fun _ => if w = Sum.inl () then 1 else 0)
    (fun k => (Pᵀ * b.ports.child k.1) k.2 w) z

theorem Frame.port (h : Frame b u P) :
    u.ports.root * portsMap b P = Pᵀ * b.ports.root := by
  ext i j
  cases j with
  | inl t =>
    have a := congrFun (congrFun h.initial i) t
    simpa [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,portsMap,
      ports,Matrix.of_apply] using a.symm
  | inr s =>
    rcases s with ⟨c,k⟩
    have a := congrFun (congrFun (h.step c) i) k
    simpa [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,portsMap,
      ports,Matrix.of_apply,Prod.mk.injEq,ite_and] using a.symm

theorem child_map (u : Basis X) (b : Basis I) (P : Matrix I X ℝ) (c : Bool) :
    u.ports.child c * portsMap b P = Pᵀ * b.ports.child c := by
  ext i j
  simp [Matrix.mul_apply,portsMap,ports]

omit [DecidableEq I] [DecidableEq X] in
theorem chain {T : Type} (A : Matrix I T ℝ) (C : Matrix X I ℝ) (B : Matrix X X ℝ) :
    pull A (pull C B) = pull (C*A) B := by
  simp only [pull,transpose_mul,Matrix.mul_assoc]

theorem Frame.test (h : Frame b u P) (K F : Matrix X X ℝ) :
    Ends.test b.ports (pull Pᵀ K) (pull Pᵀ F) =
      pull (portsMap b P) (Ends.test u.ports K F) := by
  have step : pull Pᵀ K - pull Pᵀ F = pull Pᵀ (K-F) := by
    simp only [pull,Matrix.sub_mul,Matrix.mul_sub]
  unfold Ends.test
  rw [step,chain,chain,chain,← h.port,← child_map u b P,← child_map u b P]
  simp only [pull,transpose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]

theorem Frame.stores (h : Frame b u P) {K : Matrix X X ℝ}
    (g : Stores (u.side false) K) : Stores (b.side false) (pull Pᵀ K) := by
  obtain ⟨F,d,e⟩ := g
  refine ⟨pull Pᵀ F,pos_pull d _,?_⟩
  change (Ends.test b.ports _ _).PosSemidef
  rw [h.test]
  exact pos_pull (E := Ends.test u.ports K F) e _

omit [Fintype I] [DecidableEq I] [DecidableEq X] in
theorem Frame.unit (h : u.read * Pᵀ = b.read) :
    pull Pᵀ (unitForm u.read) = unitForm b.read := by
  unfold unitForm
  rw [chain,h]

theorem Frame.below (h : Frame b u P) (hr : u.read * Pᵀ = b.read) (m : ℝ)
    {H : Matrix X X ℝ} (g : Stores (u.side false) (H - m • unitForm u.read)) :
    Stores (b.side false) (pull Pᵀ H - m • unitForm b.read) := by
  rw [← Frame.unit hr]
  have f := h.stores g
  simpa only [pull,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] using f

theorem Frame.above (h : Frame b u P) (hr : u.read * Pᵀ = b.read) (p : ℝ)
    {H : Matrix X X ℝ} (g : Stores (u.side false) (p • unitForm u.read - H)) :
    Stores (b.side false) (p • unitForm b.read - pull Pᵀ H) := by
  rw [← Frame.unit hr]
  have f := h.stores g
  simpa only [pull,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] using f

end
end Theory.KitaevCut.Inset.Ends.Project
