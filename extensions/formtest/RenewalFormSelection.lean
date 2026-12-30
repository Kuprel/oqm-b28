import RenewalFormProducts

/-!
# Encoding the selected output squares

The recursion expands only the specified output words. Its coefficients
are linear forms in the three collections of split coordinates.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Polynomial
open Matrix Galerkin Transfer
noncomputable section

def useMiddle (p q : Series) : Word → Scalar
  | [] => oneSlot none p q
  | [i] => oneSlot (some i) p q
  | i :: j :: t => oneSlot (some j) (p ⋆ᵣ letter [i]) (letter t ⋆ᵣ q)

def gated (z : Bool) (p q : Series) (w : Word) : Scalar :=
  if z then if closedGate w then useMiddle p q w else 0 else useMiddle p q w

def preCat (p : Series) (F : Word → Scalar) : Word → Scalar
  | [] => p [] • F []
  | i :: w => p [] • F (i :: w) + preCat (tailAt i p) F w

def postCat (F : Word → Scalar) (q : Series) : Word → Scalar
  | [] => q [] • F []
  | i :: w => q (i :: w) • F [] + postCat (fun v => F (i :: v)) q w

theorem middle_eval (u p q : Series) (w : Word) :
    valueAt u (useMiddle p q w) = locate (nearby u) p q w := by
  rcases w with _|⟨i,_|⟨j,w⟩⟩ <;> rw [useMiddle,one_slot,locate]

theorem gated_eval (u : Series) (z : Bool) (p q : Series) :
    (fun w => valueAt u (gated z p q w)) = clip z (locate (nearby u) p q) := by
  funext w
  cases z <;> by_cases hw : closedGate w <;> simp [gated,clip,mask,hw,middle_eval]

theorem pre_eval (u p : Series) (F : Word → Scalar) (w : Word) :
    valueAt u (preCat p F w) = (p ⋆ᵣ (fun t => valueAt u (F t))) w := by
  induction w generalizing p with
  | nil => rw [preCat,map_smul,smul_eq_mul,mul]
  | cons i w ih => rw [preCat,map_add,map_smul,smul_eq_mul,mul,ih]

theorem post_eval (u : Series) (F : Word → Scalar) (q : Series) (w : Word) :
    valueAt u (postCat F q w) = ((fun t => valueAt u (F t)) ⋆ᵣ q) w := by
  induction w generalizing F with
  | nil => rw [postCat,map_smul,smul_eq_mul,mul,_root_.mul_comm]
  | cons i w ih =>
    rw [postCat,map_add,map_smul,smul_eq_mul,mul,ih,_root_.mul_comm (q (i :: w))]
    rfl

variable {I J : Type} [Fintype I] [Fintype J]

def atTile (a : Basis I) (b : Basis J) (k : PairIndex I J) :=
  preCat (a.col true k.2.1.1) (postCat (gated k.1 (a.col true k.2.2.1)
    (b.col false k.2.2.2)) (b.col false k.2.1.2))

theorem tile_eval (u : Series) (a : Basis I) (b : Basis J) (k : PairIndex I J) (w : Word) :
    valueAt u (atTile a b k w) = selected a b (nearby u) k w := by
  rw [atTile,pre_eval]
  simp only [post_eval,gated_eval,selected]

end
end Theory.KitaevCut.Renewal.Ends.Polynomial
