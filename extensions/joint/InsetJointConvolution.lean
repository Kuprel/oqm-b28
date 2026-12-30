import InsetJointPair

/-!
# From a bound on pairs to the split inequalities
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

abbrev Radius := Set.Icc (1.01175:ℝ) 1.01275
abbrev OutputRadius := Set.Icc (1.01175:ℝ) 1.0125

theorem input {r : ℝ} (h : r ∈ OutputRadius) : r ∈ Radius := ⟨h.1,by linarith [h.2]⟩

def PairEstimate (e C : ℝ) : Prop :=
  ∀ {s t a b f g}, s ∈ Radius → t ∈ Radius → AtMost s a f → AtMost t b g →
    ∀ S : Finset Pair, ∑ p ∈ S, cost e s t f g p ≤ C * a^2 * b^2

variable {e s t r a b C d : ℝ} {f g : Series}

theorem from_pairs (h : PairEstimate e C)
    (hr : r ∈ OutputRadius) (hs : s ∈ Radius) (ht : t ∈ Radius)
    (hd : 0 ≤ d) (hc : 1.0125^2*C ≤ 2.415^2)
    (hp : grade f = f) (hf : AtMost s a f) (hg : AtMost t b g)
    (hw : Admits r s t d) :
    AtMost r (2.415*d*a*b) (bil e f g) := by
  have hr0 : 0 < r := by linarith [hr.1]
  have hs0 : 0 < s := by linarith [hs.1]
  have ht0 : 0 < t := by linarith [ht.1]
  have ha := hf.nonneg
  have hb := hg.nonneg
  apply AtMost.of_words (by positivity)
  intro W
  have hdj : (↑W : Set Word).PairwiseDisjoint eligible := by
    intro i _ j _ hne
    exact Finset.disjoint_left.mpr fun p h1 h2 =>
      hne ((mem_eligible.mp h1).1.symm.trans (mem_eligible.mp h2).1)
  apply (sum_le_sum (fun w (_ : w ∈ W) => per_word hp g e hr0 hs0 ht0 (hw w))).trans
  rw [← Finset.mul_sum,← sum_biUnion hdj]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr0.le hr.2 2) (sq_nonneg d)) (sum_nonneg fun _ _ => nonneg ..)).trans
  apply (mul_le_mul_of_nonneg_left (h hs ht hf hg _) (by positivity : 0 ≤ d^2*1.0125^2)).trans
  calc
    _ = (1.0125^2*C)*d^2*a^2*b^2 := by ring
    _ ≤ 2.415^2*d^2*a^2*b^2 := by gcongr
    _ = _ := by ring

theorem PairEstimate.products (h : PairEstimate e C) (hc : 1.0125^2*C ≤ 2.415^2) :
    Newton.SplitBounds e 2.415 := by
  constructor
  · intro r t d u v a b hr hrt ht hd hb hu hv bu bv
    have h1 : r ∈ OutputRadius := ⟨hr,hrt.le.trans ht⟩
    have h2 : t ∈ OutputRadius := ⟨hr.trans hrt.le,ht⟩
    obtain ⟨hl,hg,_⟩ := admits hr hrt ht hb
    refine ⟨from_pairs h h1 (input h2) (input h1) hd hc hu.even bu bv hl, ?_⟩
    apply (from_pairs h h1 (input h1) (input h2) hd hc hv.even bv bu hg).enlarge
    exact le_of_eq (by ring)
  · intro r t d u a hr hrt ht hd hb hu bu
    have h1 : r ∈ OutputRadius := ⟨hr,hrt.le.trans ht⟩
    have h2 : t ∈ OutputRadius := ⟨hr.trans hrt.le,ht⟩
    obtain ⟨_,_,hw⟩ := admits hr hrt ht hb
    apply (from_pairs h h1 (input h2) (input h2) (by positivity) hc hu.even bu bu hw).enlarge
    exact le_of_eq (by ring)

end
end Theory.KitaevCut.Inset.Joint
