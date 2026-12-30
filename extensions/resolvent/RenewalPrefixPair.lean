import RenewalPrefixSystem

/-!
# Resolving both possible orders of prefix substitution

In the equal case both correlations contribute their constant term.
The subtraction removes one copy.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {a : Basis I} {b : Basis J} {f g : Series}

theorem pref_source_sum (x : I × J → ℝ) (i : I) (j : J)
    (u : I → ℝ) (v : J → ℝ) (c : ℝ) :
    (x ⬝ᵥ fun y =>
      (1 : Matrix I I ℝ) i y.1 * v y.2 + (1 : Matrix J J ℝ) j y.2 * u y.1 -
      (1 : Matrix I I ℝ) i y.1 * (1 : Matrix J J ℝ) j y.2 * c) =
    (fun y => x (i,y)) ⬝ᵥ v + (fun y => x (y,j)) ⬝ᵥ u - x (i,j) * c := by
  simp [dotProduct,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite,
    _root_.mul_sub,_root_.mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib]

omit [DecidableEq I] in
theorem pref_build {p : I → Series} (hp : ∀ i, Fast (p i)) (x : I → ℝ)
    (hf : Fast f) (hg : Fast g) :
    pair 1 (build p x ⋆ᵣ f) g =
      x ⬝ᵥ (fun i => pair 1 (p i ⋆ᵣ f) g) := by
  rw [build_join,pair_comm,inner_build (by norm_num) (fun i => ((hp i).cat hf).finite)
    hg.finite]
  rfl

theorem prefix_pair (ha : a.Stable) (hb : b.Stable) (i : I) (j : J)
    (hf : Fast f) (hg : Fast g) :
    pair 1 (a.col true i ⋆ᵣ f) (b.col true j ⋆ᵣ g) =
      pair 1 f (shiftRight a b i j ⋆ᵣ g) +
      pair 1 (shiftLeft a b i j ⋆ᵣ f) g - common a b (i,j) * pair 1 f g := by
  rw [prefPair_contract ha hb i j hf hg,shiftLeft,shiftRight,
    pref_build (ha.response_fast _ _) _ hf hg,pair_comm f (_ ⋆ᵣ g),
    pref_build (hb.response_fast _ _) _ hg hf]
  unfold prefSource
  simp only [pair_comm (b.response true j _ ⋆ᵣ g) f]
  exact pref_source_sum (common a b) i j
    (fun x => pair 1 (a.response true i x ⋆ᵣ f) g)
    (fun y => pair 1 f (b.response true j y ⋆ᵣ g)) (pair 1 f g)

end
end Theory.KitaevCut.Renewal.Ends
