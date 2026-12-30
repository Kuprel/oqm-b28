import RenewalMatchedExistence

/-!
# The common-prefix Gram vector

The representation reads words backwards. Hence a correlation with
a fixed left column propagates the other column by its response.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {a : Basis I} {b : Basis J}

def startPair (a : Basis I) (b : Basis J) (x : I × J) : ℝ :=
  a.seed x.1 * b.seed x.2

def common (a : Basis I) (b : Basis J) (x : I × J) : ℝ :=
  pair 1 (a.col true x.1) (b.col true x.2)

omit [DecidableEq I] [DecidableEq J] in
theorem common_eq (a : Basis I) (b : Basis J) (x : I × J) :
    common a b x = pair 1 (a.col false x.1) (b.col false x.2) := by
  rw [common,a.mirror_col,b.mirror_col,pair_reverse]

theorem common_step (ha : a.Stable) (hb : b.Stable) :
    common a b = startPair a b + matched a.trans b.trans *ᵥ common a b := by
  have hh : common a b = fun y => pair 1 (a.col false y.1) (b.col false y.2) :=
    funext (common_eq a b)
  funext x
  rw [common_eq,Pi.add_apply,startPair,hh,pair_bits (ha.margin false _) (hb.margin false _),
    a.col_empty,b.col_empty,a.col_bit,b.col_bit,a.col_bit,b.col_bit,
    matched_apply (ha.margin false) (hb.margin false) a.trans b.trans x]

theorem common_finite {L : Joint I J} (ha : a.Stable) (hb : b.Stable)
    (hL : Resolves (matched a.trans b.trans) L) :
    common a b = L *ᵥ startPair a b := hL.solution (common_step ha hb)

omit [DecidableEq I] in
theorem Fast.builds {p : I → Series} (hp : ∀ i, Fast (p i)) (x : I → ℝ) :
    Fast (build p x) := by
  classical
  unfold build
  suffices ∀ S : Finset I, Fast (∑ j ∈ S, x j • p j) from this _
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Stops.fast (n := 0) (fun _ _ => rfl)
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact ((hp j).scaled _).add ih

def shiftLeft (a : Basis I) (b : Basis J) (i : I) (j : J) :=
  build (a.response true i) (fun x => common a b (x,j))

def shiftRight (a : Basis I) (b : Basis J) (i : I) (j : J) :=
  build (b.response true j) (fun y => common a b (i,y))

omit [DecidableEq J] in
theorem shiftLeft_fast (ha : a.Stable) (b : Basis J) (i : I) (j : J) :
    Fast (shiftLeft a b i j) := Fast.builds (ha.response_fast _ _) _

omit [DecidableEq I] in
theorem shiftRight_fast (hb : b.Stable) (a : Basis I) (i : I) (j : J) :
    Fast (shiftRight a b i j) := Fast.builds (hb.response_fast _ _) _

end
end Theory.KitaevCut.Renewal.Ends
