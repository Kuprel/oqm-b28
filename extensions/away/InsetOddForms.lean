import InsetOddRaw

/-!
# Local forms for a two-way filter on the binary tree
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Inset.Machine.Odd
open Guard Shell Ends Matrix KitaevCheck Vault
noncomputable section

abbrev State (I : Type) := I ⊕ I
abbrev Local (I : Type) := Basis.Extra I ⊕ I

variable {I : Type} [Fintype I] [DecidableEq I] (a : Basis I) (Y : Matrix I I ℝ)

def feed (c : Bool) (Z : Matrix I I ℝ) : Matrix I (Basis.Extra I) ℝ :=
  Matrix.of fun i => Sum.elim (fun _ => 0) (fun d => if d.1=c then Z i d.2 else 0)

def parent : Matrix (State I) (Local I) ℝ :=
  Matrix.fromBlocks a.ports.root 0 0 1

def kid (c : Bool) : Matrix (State I) (Local I) ℝ :=
  Matrix.fromBlocks (feed c 1) 0 (feed c Yᵀ) (a.trans c)ᵀ

def first : Matrix (State I) I ℝ := Matrix.fromRows 1 Yᵀ

def pay : Matrix (State I) (State I) ℝ :=
  Matrix.fromBlocks 0 0 0 (Matrix.of fun i j => a.initial i () * a.initial j ())

def fee (I : Type) [DecidableEq I] : Matrix (Local I) (Local I) ℝ :=
  Matrix.of fun i j => if i = Sum.inl (Sum.inl ()) ∧ j = Sum.inl (Sum.inl ()) then 1/16 else 0

def fence : Matrix I I ℝ := Matrix.of fun i j => 4 * a.read () i * a.read () j

variable (P : Matrix (State I) (State I) ℝ)

def balance :=
  pull (kid a Y false) (P + pay a) + pull (kid a Y true) (P + pay a) -
    pull (parent a) P - fee I

def lid := pull (first Y) P + fence a

structure Controls : Prop where
  split : (balance a Y P).PosSemidef
  cap : (lid a Y P).PosSemidef

end
end Theory.KitaevCut.Inset.Machine.Odd
