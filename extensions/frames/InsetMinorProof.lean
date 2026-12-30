import InsetMinorOrder

/-!
# From three entrywise approximations to the overlap estimate
-/

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 500000
namespace Theory.KitaevCut.Inset.Machine.Minor
open Matrix Ends Galerkin Transfer
noncomputable section

variable {I J U V : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
theorem swap_gain (K : Matrix J I ℝ) (a : U ≃ I) (b : V ≃ J)
    (M : Matrix U U ℝ) (B : Matrix V V ℝ) (g : ℝ) :
    (g • M - pull (K.submatrix b a * M) B).submatrix a.symm a.symm =
      g • M.submatrix a.symm a.symm -
      pull (K * M.submatrix a.symm a.symm) (B.submatrix b.symm b.symm) := by
  have h := restore K b a
  conv_rhs => rw [← h]
  simp only [pull,Matrix.mul_assoc,submatrix_mul_equiv,transpose_submatrix,
    submatrix_sub,submatrix_smul,Pi.sub_apply,Pi.smul_apply,transpose_mul]

variable [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V]
variable {k : Ends.Model I J} {m : Ends.Model U V} {v : ListData} {c : Row}

structure Rounds (v : ListData) (k : Ends.Model I J) : Prop where
  left : k.data.a.Stable
  right : k.data.b.Stable
  entries : ∃ (d : k.Solves) (a : X ≃ k.Slot 1) (b : Y ≃ k.Slot (-1)),
    Rounded v.source (k.sector d 1) a ∧ Rounded v.target (k.sector d (-1)) b ∧
    Box ((k.block d).submatrix b a - v.delta) (1/2^115)

omit [DecidableEq I] [DecidableEq J] in
theorem gain_relabeled (K : Matrix J I ℝ) (a : X ≃ I) (b : Y ≃ J) :
    (gain v (K.submatrix b a)).submatrix a.symm a.symm =
      (0.05:ℝ)^2 • v.source.submatrix a.symm a.symm -
      pull (K * v.source.submatrix a.symm a.symm) (v.target.submatrix b.symm b.symm) := by
  unfold gain
  rw [← Matrix.mul_assoc]
  exact swap_gain K a b v.source v.target _

theorem Accepted.small (h : Accepted v) (t : Rounds v k) : Project.Small k 0.05 := by
  obtain ⟨d,a,b,hp,hq,hk⟩ := t.entries
  have e := sectorPSD t.left t.right d 1
  have f := sectorPSD t.left t.right d (-1)
  have u := hp.upper h.symE e (by norm_num [X])
  have w := hq.upper h.symF f (by norm_num [Y])
  refine ⟨by norm_num,t.left,t.right,d,v.source.submatrix a.symm a.symm,v.target.submatrix b.symm b.symm,1/2000000,by norm_num,
    (full e u).1,u.posSemidef,(full f w).2,?_⟩
  rw [← gain_relabeled (k.block d) a b]
  exact (h.positive hk).posSemidef.submatrix _

theorem Accepted.overlap (h : Accepted v) (t : Rounds v k) (hc : m.Valid c)
    {P : Matrix U I ℝ} {N : Matrix V J ℝ}
    (hw : Project.Expansion m k P N) (hd : c.d = 0.05) : m.FiniteTest c.d := by
  have ha : Project.Small k c.d := hd.symm ▸ h.small t
  exact ha.accepted hc hw

end
end Theory.KitaevCut.Inset.Machine.Minor
