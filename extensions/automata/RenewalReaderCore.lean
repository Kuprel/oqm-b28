import RenewalFormClaim

/-!
# Finite linear representations of the columns

All walks here read physical words from left to right. The output
map sends a starting state to its entire series of coefficients.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Automata
open Matrix Galerkin Transfer
noncomputable section

structure Reader where
  E : Type
  [grp : AddCommGroup E]
  [modl : Module ℝ E]
  [fd : FiniteDimensional ℝ E]
  step : Bool → E →ₗ[ℝ] E
  obs : E →ₗ[ℝ] ℝ

attribute [instance] Reader.grp Reader.modl Reader.fd

namespace Reader
variable (A : Reader)

def walk (z : A.E) (w : Word) := Machine.walk (fun c => A.step c) z w

@[simp] theorem walk_nil (z : A.E) : A.walk z [] = z := rfl

@[simp] theorem walk_cons (c : Bool) (z : A.E) (w : Word) :
    A.walk z (c :: w) = A.walk (A.step c z) w := rfl

theorem walk_snoc (c : Bool) (z : A.E) (w : Word) :
    A.walk z (w ++ [c]) = A.step c (A.walk z w) :=
  Machine.walk_append _ _ _ _

def read : A.E →ₗ[ℝ] Series where
  toFun z w := A.obs (A.walk z w)
  map_add' := by
    intro a b
    funext w
    change A.obs (A.walk (a+b) w) = A.obs (A.walk a w) + A.obs (A.walk b w)
    induction w generalizing a b with
    | nil => simp
    | cons c w ih => simp only [walk_cons,map_add,ih]
  map_smul' := by
    intro r a
    funext w
    change A.obs (A.walk (r • a) w) = r • A.obs (A.walk a w)
    induction w generalizing a with
    | nil => simp
    | cons c w ih => simp only [walk_cons,map_smul,ih]

@[simp] theorem read_nil (z : A.E) : A.read z [] = A.obs z := rfl
@[simp] theorem read_head (c : Bool) (z : A.E) :
    tailAt c (A.read z) = A.read (A.step c z) := rfl

theorem identifies (F : A.E → Series)
    (h : ∀ z, F z [] = A.obs z)
    (t : ∀ c z, tailAt c (F z) = F (A.step c z)) (z : A.E) :
    A.read z = F z := Machine.identify (fun c => A.step c) A.obs F h t z

end Reader

structure Rep (f : Series) where
  A : Reader
  z : A.E
  spec : A.read z = f

end
end Theory.KitaevCut.Renewal.Ends.Automata
