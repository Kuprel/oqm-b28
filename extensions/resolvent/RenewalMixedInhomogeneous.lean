import RenewalMixedResponse

/-!
# One split against an unsplit column

The same mixed resolvent evaluates this pairing for every choice of the
three terminal indices. Only the right Gram vector enters the source.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {p q f : Series}

theorem pair_one_cut (hp : Fast p) (hq : Fast q) (hf : Fast f) :
    pair 1 (p ⋆ᵣ f) q =
      p [] * pair 1 f q + (pair 1 (tailAt false p ⋆ᵣ f) (tailAt false q) +
        pair 1 (tailAt true p ⋆ᵣ f) (tailAt true q)) := by
  rw [pair_bits (hp.cat hf) hq,tailAt_mul,tailAt_mul,
    pair_left_add ((hf.tail false).scaled _) ((hp.tail false).cat hf) (hq.tail false),
    pair_left_add ((hf.tail true).scaled _) ((hp.tail true).cat hf) (hq.tail true),
    scale_pair,scale_pair,pair_bits hf hq]
  simp only [mul]
  ring

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {a : Basis I} {b : Basis J}

def oneSide (a : Basis I) (b : Basis J) (i : I) (j : J) (x : I × J) :=
  pair 1 (a.response true i x.1 ⋆ᵣ b.col false j) (b.col false x.2)

def oneSource (D : J × J → ℝ) (i : I) (j : J) (x : I × J) :=
  (1 : Matrix I I ℝ) i x.1 * D (j,x.2)

theorem oneSide_step (ha : a.Stable) (hb : b.Stable) (i : I) (j : J) :
    oneSide a b i j = oneSource (pairedCol b) i j + mixedStep a b *ᵥ oneSide a b i j := by
  funext x
  rw [Pi.add_apply]
  unfold oneSide oneSource pairedCol mixedStep
  rw [pair_one_cut (ha.response_fast _ _ _) (hb.margin false _) (hb.margin false _),
    a.start,a.bit_left,b.col_bit,a.bit_left,b.col_bit,build_join,build_join]
  refine congrArg₂ (· + ·) rfl ?_
  exact matched_apply (fun k => (ha.response_fast true i k).cat (hb.margin false j))
    (hb.margin false) (fun c => (a.trans c)ᵀ) b.trans x

def firstSolve (L : Joint I J) (D : J × J → ℝ) (i : I) (j : J) :=
  L *ᵥ oneSource D i j

theorem oneSide_value {L : Joint I J} (ha : a.Stable) (hb : b.Stable)
    (hL : Resolves (mixedStep a b) L) (i : I) (j : J) :
    oneSide a b i j = firstSolve L (pairedCol b) i j :=
  hL.solution (oneSide_step ha hb i j)

end
end Theory.KitaevCut.Renewal.Ends
