import RenewalReaderClaim

/-!
# Every linear witness admits a finite table

Choose any basis of the common source. The rows are the images of
its basis vectors, and the two transition tables are the coordinates
of their successors.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Automata
open Matrix Galerkin Transfer
noncomputable section

variable {f g : Series} {a : Rep f} {b : Rep g}

def Witness.table (t : Witness a b) : Table a b (Fin (Module.finrank ℝ t.source.E)) := by
  let B := Module.finBasis ℝ t.source.E
  refine
    { l := fun i => t.p (B i)
      r := fun i => t.q (B i)
      start := fun i => B.repr t.z i
      T := fun c => Matrix.of fun i j => B.repr (t.source.step c (B i)) j
      left := ?_, right := ?_, first := ?_, second := ?_
      same := fun i => DFunLike.congr_fun t.output (B i) }
  · simpa only [map_sum,map_smul,t.first] using congrArg t.p (B.sum_repr t.z)
  · simpa only [map_sum,map_smul,t.second] using congrArg t.q (B.sum_repr t.z)
  · intro c i
    refine (DFunLike.congr_fun (t.stepP c) (B i)).trans ?_
    simpa only [LinearMap.comp_apply,of_apply,map_sum,map_smul] using
      congrArg t.p (B.sum_repr (t.source.step c (B i))).symm
  · intro c i
    refine (DFunLike.congr_fun (t.stepQ c) (B i)).trans ?_
    simpa only [LinearMap.comp_apply,of_apply,map_sum,map_smul] using
      congrArg t.q (B.sum_repr (t.source.step c (B i))).symm

theorem tied_iff (a : Rep f) (b : Rep g) : Tied a b ↔ f = g := by
  refine ⟨Tied.sound,fun h => ?_⟩
  obtain ⟨t⟩ := (has_witness a b).mpr h
  exact ⟨_,inferInstance,⟨t.table⟩⟩

theorem compared_iff (a : Rep f) (b : Rep g) : Compared f g ↔ f = g :=
  ⟨Compared.sound,fun h => ⟨a,b,(has_witness a b).mpr h⟩⟩

end
end Theory.KitaevCut.Renewal.Ends.Automata
