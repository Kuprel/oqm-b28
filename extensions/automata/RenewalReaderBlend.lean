import RenewalReaderEnds

/-!
# Linear combinations and the two prefix correlations
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Automata
open Matrix Galerkin Transfer
noncomputable section

namespace Rep
variable {I J : Type} [Fintype I] [Fintype J]

def blend {p : I → Series} (a : ∀ i, Rep (p i)) (x : I → ℝ) : Rep (build p x) := by
  let V := (i : I) → (a i).A.E
  let A : Reader :=
    { E := V
      step := fun c => LinearMap.pi fun i => ((a i).A.step c).comp (LinearMap.proj i)
      obs := ∑ i, x i • ((a i).A.obs.comp (LinearMap.proj i) : V →ₗ[ℝ] ℝ) }
  let F (z : V) := ∑ i, x i • (a i).A.read (z i)
  have hn (z : A.E) : F z [] = A.obs z := by
    dsimp only [F,A]
    simp only [Finset.sum_apply,Pi.smul_apply,Reader.read_nil,LinearMap.sum_apply,
      LinearMap.smul_apply,LinearMap.comp_apply]
    rfl
  have ht (c : Bool) (z : A.E) : tailAt c (F z) = F (A.step c z) := by
    funext w
    simp only [tailAt,F,Finset.sum_apply,Pi.smul_apply]
    rfl
  refine ⟨A,fun i => (a i).z,(A.identifies F hn ht _).trans ?_⟩
  exact Finset.sum_congr rfl (fun i _ => congrArg (x i • ·) (a i).spec)

variable [DecidableEq I] [DecidableEq J]

def shorter (a : Basis I) (b : Basis J) (i : I) (j : J) : Rep (shiftLeft a b i j) :=
  blend (responseLeft a i) (fun k => common a b (k,j))

def longer (a : Basis I) (b : Basis J) (i : I) (j : J) : Rep (shiftRight a b i j) :=
  blend (responseLeft b j) (fun k => common a b (i,k))

end Rep

end
end Theory.KitaevCut.Renewal.Ends.Automata
