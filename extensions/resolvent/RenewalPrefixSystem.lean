import RenewalPrefixCorrelation

/-!
# Pairing two represented prefixes with arbitrary tails

A single system accounts for all positive common prefix lengths.
Its transpose occurs in the Gram recurrence.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {a : Basis I} {b : Basis J} {f g : Series}

def prefPair (a : Basis I) (b : Basis J) (i : I) (j : J) (f g : Series) (x : I × J) :=
  pair 1 (a.response true i x.1 ⋆ᵣ f) (b.response true j x.2 ⋆ᵣ g)

def prefSource (a : Basis I) (b : Basis J) (i : I) (j : J) (f g : Series) (x : I × J) :=
  (1 : Matrix I I ℝ) i x.1 * pair 1 f (b.response true j x.2 ⋆ᵣ g) +
  (1 : Matrix J J ℝ) j x.2 * pair 1 (a.response true i x.1 ⋆ᵣ f) g -
  (1 : Matrix I I ℝ) i x.1 * (1 : Matrix J J ℝ) j x.2 * pair 1 f g

theorem prefPair_step (ha : a.Stable) (hb : b.Stable) (i : I) (j : J)
    (hf : Fast f) (hg : Fast g) :
    prefPair a b i j f g = prefSource a b i j f g +
      (matched a.trans b.trans)ᵀ *ᵥ prefPair a b i j f g := by
  funext x
  rw [Pi.add_apply,prefSource,← matched_dual]
  unfold prefPair
  rw [cross_step (ha.response_fast _ _ _) hg hf (hb.response_fast _ _ _),a.start,b.start,
    a.bit_left,b.bit_left,a.bit_left,b.bit_left,build_join,build_join,build_join,build_join,
    add_assoc]
  refine congrArg₂ (· + ·) rfl ?_
  exact matched_apply (fun k => (ha.response_fast true i k).cat hf)
    (fun k => (hb.response_fast true j k).cat hg)
    (fun c => (a.trans c)ᵀ) (fun c => (b.trans c)ᵀ) x

theorem prefPair_contract (ha : a.Stable) (hb : b.Stable) (i : I) (j : J)
    (hf : Fast f) (hg : Fast g) :
    pair 1 (a.col true i ⋆ᵣ f) (b.col true j ⋆ᵣ g) =
      common a b ⬝ᵥ prefSource a b i j f g := by
  rw [← dual_eval _ (common_step ha hb) (prefPair_step ha hb i j hf hg),
    a.from_seed,b.from_seed,build_join,build_join,
    pair_builds (fun k => (ha.response_fast true i k).cat hf)
      (fun k => (hb.response_fast true j k).cat hg),dotProduct,Fintype.sum_prod_type]
  rfl

end
end Theory.KitaevCut.Renewal.Ends
