import InsetStrictGainCoordinates

/-!
# Coordinate maps for both orientations
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Guard Matrix
noncomputable section

structure Charts {E : Type} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (M : Model E) (x : Exact d) where
  row : E →ₗ[ℝ] C d
  col : Column E →ₗ[ℝ] C d
  eval : ∀ z l, l z = row z ⬝ᵥ col l
  nextRow : ∀ b z, row (M.T b z) = row z ᵥ* x.T b
  nextCol : ∀ b l, col ((M.T b).dualMap l) = x.T b *ᵥ col l
  a : row M.a = x.a
  b : col M.b = x.b
  p : row M.p = x.p
  q : col M.q = x.q

namespace Joint

variable {n m : ℕ} {s t : Dyadic.Data} {L K : Proposal}
variable (h : Accepted s n L) (g : Accepted t m K)

def readRow : Space n × Space m →ₗ[ℝ] C (n+m) where
  toFun z := Fin.append (h.basis.equivFun z.1) (g.basis.equivFun z.2)
  map_add' := by
    intro x y
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [Fin.append_left,Fin.append_right]
  map_smul' := by
    intro c x
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [Fin.append_left,Fin.append_right]

def readCol : Column (Space n × Space m) →ₗ[ℝ] C (n+m) where
  toFun l := Fin.append (fun i => l (h.basis i,0)) (fun j => l (0,g.basis j))
  map_add' := by
    intro x y
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [Fin.append_left,Fin.append_right]
  map_smul' := by
    intro c x
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [Fin.append_left,Fin.append_right]

theorem evaluate (z : Space n × Space m) (l : Column (Space n × Space m)) :
    l z = readRow h g z ⬝ᵥ readCol h g l := by
  change _ = Fin.append (h.basis.equivFun z.1) (g.basis.equivFun z.2) ⬝ᵥ
    Fin.append (fun i => l (h.basis i,0)) (fun j => l (0,g.basis j))
  rw [append_pair]
  have hl := StrictRun.apply_column h (l.comp (LinearMap.inl ℝ _ _)) z.1
  have hr := StrictRun.apply_column g (l.comp (LinearMap.inr ℝ _ _)) z.2
  change l (z.1,0) = h.basis.equivFun z.1 ⬝ᵥ (fun i => l (h.basis i,0)) at hl
  change l (0,z.2) = g.basis.equivFun z.2 ⬝ᵥ (fun j => l (0,g.basis j)) at hr
  rw [← hl,← hr,← map_add]
  simp

theorem col_apply (e : ℝ) (b : Bool) (l : Column (Space n)) (i : Fin n) :
    l ((actual h e).T b (h.basis i)) = (s.trans n b *ᵥ fun j => l (h.basis j)) i := by
  rw [StrictRun.apply_column h l,StrictRun.transition,StrictRun.standard_basis,
    standard,Pi.basisFun_apply,Matrix.single_vecMul,one_smul]
  rfl

theorem col_step (u v : ℝ) (b : Bool) (l : Column (Space n × Space m)) :
    readCol h g (((difference (actual h u) (actual g v)).T b).dualMap l) =
      joinMat (s.trans n b) (t.trans m b) *ᵥ readCol h g l := by
  let F := (difference (actual h u) (actual g v)).T b
  change Fin.append (fun i => l (F (h.basis i,0))) (fun j => l (F (0,g.basis j))) =
    joinMat _ _ *ᵥ Fin.append (fun i => l (h.basis i,0)) (fun j => l (0,g.basis j))
  rw [col_join]
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.append_left,Fin.append_left]
    change l ((actual h u).T b (h.basis j),(actual g v).T b 0) = _
    rw [map_zero]
    exact col_apply h u b (l.comp (LinearMap.inl ℝ _ _)) j
  · intro j
    rw [Fin.append_right,Fin.append_right]
    change l ((actual h u).T b 0,(actual g v).T b (g.basis j)) = _
    rw [map_zero]
    exact col_apply g v b (l.comp (LinearMap.inr ℝ _ _)) j

theorem col_sum (u : Column (Space n)) (v : Column (Space m)) :
    readCol h g (u.coprod v) =
    Fin.append (StrictRun.functional h u) (StrictRun.functional g v) := by
  change Fin.append (fun i => u (h.basis i)+v 0) (fun j => u 0+v (g.basis j)) = _
  simp only [map_zero,_root_.zero_add,_root_.add_zero]
  rfl

end Joint
end
end Theory.KitaevCut.Inset.Machine.StrictGain
