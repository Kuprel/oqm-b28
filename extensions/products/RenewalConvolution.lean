import RenewalWeights

/-!
# Splitting at a separator in weighted Hilbert norms

At each word use Cauchy–Schwarz with the separator weights. Over a
finite set of output words each pair occurs once, so the remaining
double sum is bounded by a product of sums.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Separator
open Finset Lengths
noncomputable section

structure RunBall (t b : ℝ) (g : Series) : Prop where
  nonneg : 0 ≤ b
  bound : ∀ W : Finset Word, ∑ w ∈ W, point t g w / weight (initial w) ≤ b^2

variable {f g : Series} {r s t a b d : ℝ}

def pairCost (s t : ℝ) (f g : Series) (p : Pair) : ℝ :=
  point s f p.1 * (point t g p.2 / weight (initial p.2))

theorem cost_nonneg (s t : ℝ) (f g : Series) (p : Pair) :
    0 ≤ pairCost s t f g p :=
  mul_nonneg (point_nonneg _ _ _) (div_nonneg (point_nonneg _ _ _) (weight_pos _).le)

theorem sum_cost (hf : AtMost s a f) (hg : RunBall t b g) (S : Finset Pair) :
    ∑ p ∈ S, pairCost s t f g p ≤ a^2 * b^2 := by
  let A := S.image Prod.fst
  let B := S.image Prod.snd
  have hs : S ⊆ A ×ˢ B := fun p hp =>
    mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  apply (sum_le_sum_of_subset_of_nonneg (f := pairCost s t f g) hs
    (fun p _ _ => cost_nonneg _ _ _ _ p)).trans
  rw [sum_product]
  apply le_trans _ (mul_le_mul (hf.words A) (hg.bound B)
    (sum_nonneg fun _ _ => div_nonneg (point_nonneg _ _ _) (weight_pos _).le) (sq_nonneg _))
  apply le_of_eq
  rw [Finset.sum_mul]
  exact sum_congr rfl fun x _ => by rw [Finset.mul_sum]; rfl

private theorem identity {w : Word} {p : Pair} (hp : p ∈ eligible w)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (f g : Series) :
    (r^w.length * (f p.1 * g p.2) / Real.sqrt (amount (r/s) (r/t) p))^2 =
    r^2 * pairCost s t f g p := by
  have h0 := amount_pos (div_pos hr hs) (div_pos hr ht) p
  rw [div_pow, Real.sq_sqrt h0.le, lengths hp, pow_add, pow_succ]
  unfold pairCost point amount
  rw [div_pow, div_pow]
  have := weight_pos (initial p.2)
  field_simp
  ring

theorem word_bound (hf : grade f = f) (g : Series) {w : Word}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hd : ∑ p ∈ eligible w, amount (r/s) (r/t) p ≤ d^2) :
    point r (f ⋆ᵣ y ⋆ᵣ g) w ≤ d^2 * r^2 * ∑ p ∈ eligible w, pairCost s t f g p := by
  let a := fun p => Real.sqrt (amount (r/s) (r/t) p)
  let b := fun p : Pair => r^w.length * (f p.1 * g p.2) / a p
  have h0 := amount_pos (div_pos hr hs) (div_pos hr ht)
  have h1 : ∑ p ∈ eligible w, a p ^ 2 ≤ d^2 := by
    apply le_trans _ hd
    exact le_of_eq (sum_congr rfl fun p _ => Real.sq_sqrt (h0 p).le)
  have h2 : ∑ p ∈ eligible w, b p ^ 2 = r^2 * ∑ p ∈ eligible w, pairCost s t f g p := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun p hp => identity hp hr hs ht _ _
  have h3 : point r (f ⋆ᵣ y ⋆ᵣ g) w = (∑ p ∈ eligible w, a p * b p)^2 := by
    rw [point, even_concat hf, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    have ha : 0 < a p := Real.sqrt_pos.mpr (h0 p)
    unfold b
    field_simp
  rw [h3, mul_assoc]
  apply (sum_mul_sq_le_sq_mul_sq _ a b).trans
  rw [← h2]
  exact mul_le_mul_of_nonneg_right h1 (sum_nonneg fun _ _ => sq_nonneg _)

theorem separate (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hd : 0 ≤ d)
    (h : grade f = f) (hf : AtMost s a f) (hg : RunBall t b g)
    (hw : ∀ w, ∑ p ∈ eligible w, amount (r/s) (r/t) p ≤ d^2) :
    AtMost r (r*d*a*b) (f ⋆ᵣ y ⋆ᵣ g) := by
  have ha := hf.nonneg
  have hb := hg.nonneg
  apply AtMost.of_words (by positivity)
  intro W
  have hdj : (↑W : Set Word).PairwiseDisjoint eligible := by
    intro i _ j _ hne
    exact Finset.disjoint_left.mpr fun p h1 h2 =>
      hne ((mem_eligible.mp h1).1.symm.trans (mem_eligible.mp h2).1)
  apply (sum_le_sum (fun w (_ : w ∈ W) => word_bound h g hr hs ht (hw w))).trans
  rw [← Finset.mul_sum, ← sum_biUnion hdj]
  apply (mul_le_mul_of_nonneg_left (sum_cost hf hg _) (by positivity : 0 ≤ d^2*r^2)).trans
  exact le_of_eq (by ring)

end
end Theory.KitaevCut.Renewal.Separator
