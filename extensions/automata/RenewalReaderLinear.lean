import RenewalReaderTable

/-!
# Sums, scalar multiples and sections of finite representations
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Automata
open Matrix Galerkin Transfer
noncomputable section

namespace Rep

variable {f g : Series}

def rewrite (a : Rep f) (h : f = g) : Rep g := ⟨a.A,a.z,a.spec.trans h⟩

def tail (a : Rep f) (c : Bool) : Rep (tailAt c f) :=
  ⟨a.A,a.A.step c a.z,congrArg (tailAt c) a.spec⟩

def scale (a : Rep f) (t : ℝ) : Rep (t • f) :=
  ⟨a.A,t • a.z,by rw [map_smul,a.spec]⟩

def negative (a : Rep f) : Rep (-f) :=
  ⟨a.A,-a.z,by rw [map_neg,a.spec]⟩

def combine (a : Rep f) (b : Rep g) : Rep (f + g) := by
  let A : Reader :=
    { E := a.A.E × b.A.E
      step := fun c => (a.A.step c).prodMap (b.A.step c)
      obs := a.A.obs.coprod b.A.obs }
  let F (z : A.E) := a.A.read z.1 + b.A.read z.2
  refine ⟨A,(a.z,b.z),?_⟩
  exact (A.identifies F (fun _ => rfl) (fun _ _ => rfl) _).trans (congrArg₂ (· + ·) a.spec b.spec)

def minus (a : Rep f) (b : Rep g) : Rep (f - g) :=
  (a.combine b.negative).rewrite (sub_eq_add_neg _ _).symm

def unit : Rep empty := by
  let A : Reader := { E := ℝ, step := fun _ => 0, obs := LinearMap.id }
  let F (z : A.E) := (show ℝ from z) • empty
  refine ⟨A,1,?_⟩
  have hs (c : Bool) (z : A.E) : tailAt c (F z) = F (A.step c z) := by
    change tailAt c ((show ℝ from z) • empty) = (0 : ℝ) • empty
    simp
  exact (A.identifies F (fun z => mul_one (show ℝ from z)) hs _).trans (one_smul ℝ _)

def null : Rep 0 := (unit.scale 0).rewrite (zero_smul ℝ _)

end Rep

end
end Theory.KitaevCut.Renewal.Ends.Automata
