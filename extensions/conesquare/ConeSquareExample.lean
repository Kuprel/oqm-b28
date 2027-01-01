import ConeSquareReject

/-!
# A three by three matrix that separates the two tests
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.ConeSquare
open InverseCone ConeWeights KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} {r v : ι → ℝ}
variable {n m k : ℕ} {b t α β p : ℝ}

/-- A Gram matrix of any rank passes the strengthened test. -/
theorem fits_gram (V : Fin k → ι → ℝ) :
    Fits (fun _ => 1) (Matrix.of (gram V)) := by
  have hz : Rows (0 : Matrix ι ι ℝ) (fun _ => 1) := by
    refine ⟨fun _ => one_pos,fun _ _ => rfl,fun _ _ _ => le_rfl,?_⟩
    simp
  apply fits_of_rows (by norm_num : (0:ℝ) < 1/2) V hz
  intro i j
  simp only [Matrix.zero_apply,symmEntry,of_apply,one_mul]
  rw [gram_swap V j i]
  linarith only

def signs3 : Fin 3 → ℝ := ![1,-1,-1]
def sample : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (gram (fun _ : Fin 1 => signs3))

theorem strict : Fits (fun _ => 1) sample ∧ ¬ Dominates (fun _ => 1) sample := by
  refine ⟨fits_gram _,reject (v := fun _ => 1) (fun _ => zero_le_one) ?_⟩
  norm_num [sample,gram,clip,symmEntry,signs3,Matrix.mulVec,dotProduct,
    Fin.sum_univ_succ,min_def]

end
end Theory.KitaevPauli.Ring.ConeSquare
