import RenewalReaderCharge

/-!
# Transitions for end columns and their responses
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Automata
open Matrix Galerkin Transfer
noncomputable section

namespace Rep
variable {I : Type} [Fintype I] [DecidableEq I]

def matrix (T : Bool → Matrix I I ℝ) (F : Word → I → ℝ)
    (h : ∀ c w, F (w ++ [c]) = T c *ᵥ F w) (i : I) : Rep (fun w => F w i) := by
  let A : Reader :=
    { E := I → ℝ
      step := fun c => Matrix.toLin' (T c)
      obs := LinearMap.proj i }
  have hh (w : Word) : A.walk (F []) w = F w := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w c ih =>
      rw [Reader.walk_snoc,ih,h]
      rfl
  exact ⟨A,F [],funext fun w => congrArg (fun u : I → ℝ => u i) (hh w)⟩

def endLeft (a : Basis I) (i : I) : Rep (a.col true i) := by
  let F (w : Word) (j : I) := a.run w.reverse j ()
  have h (c : Bool) (w : Word) : F (w ++ [c]) = a.trans c *ᵥ F w := by
    funext j
    simp only [F,List.reverse_append,List.reverse_singleton,List.singleton_append,Basis.run,
      Matrix.mul_apply,mulVec,dotProduct]
  exact matrix a.trans F h i

def endColumn (a : Basis I) (d : Bool) (i : I) : Rep (a.col d i) :=
  match d with
  | true => endLeft a i
  | false => (endLeft a i).mirror.rewrite (by
      funext w
      simp [Basis.col,reflected,Basis.order])

def responseLeft (a : Basis I) (i j : I) : Rep (a.response true i j) := by
  let F (w : Word) (k : I) := a.advance w.reverse k j
  have h (c : Bool) (w : Word) : F (w ++ [c]) = a.trans c *ᵥ F w := by
    funext k
    simp only [F,List.reverse_append,List.reverse_singleton,List.singleton_append,Basis.advance,
      Matrix.mul_apply,mulVec,dotProduct]
  exact matrix a.trans F h i

def response (a : Basis I) (d : Bool) (i j : I) : Rep (a.response d i j) :=
  match d with
  | true => responseLeft a i j
  | false => (responseLeft a i j).mirror.rewrite (by
      funext w
      simp [Basis.response,reflected,Basis.order])

end Rep

end
end Theory.KitaevCut.Renewal.Ends.Automata
