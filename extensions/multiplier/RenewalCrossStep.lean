import RenewalEndCorrelation

/-!
# Removing a common first bit

An inclusion-exclusion identity separates the contributions with an
empty first factor on either side of a pairing of two products.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Transfer Galerkin
noncomputable section

variable {p q f g : Series}

theorem pair_expand {X Y x y : Series} {a b : ℝ} (hx : Fast x) (hy : Fast y)
    (hX : Fast X) (hY : Fast Y) :
    pair 1 (a • x + X) (b • y + Y) =
      a * pair 1 x (b • y + Y) + b * pair 1 (a • x + X) y -
      a*b * pair 1 x y + pair 1 X Y := by
  rw [pair_left_add (hx.scaled a) hX ((hy.scaled b).add hY),
    pair_left_add (hx.scaled a) hX hy,scale_pair,scale_pair,
    pair_add hX.finite (hy.scaled b).finite hY.finite,pair_scale]
  ring

theorem cross_bit (hp : Fast p) (hq : Fast q) (hf : Fast f) (hg : Fast g) (i : Bool) :
    pair 1 (tailAt i (p ⋆ᵣ f)) (tailAt i (g ⋆ᵣ q)) =
    p [] * pair 1 (tailAt i f) (tailAt i (g ⋆ᵣ q)) +
    g [] * pair 1 (tailAt i (p ⋆ᵣ f)) (tailAt i q) -
    p [] * g [] * pair 1 (tailAt i f) (tailAt i q) +
    pair 1 (tailAt i p ⋆ᵣ f) (tailAt i g ⋆ᵣ q) := by
  simp only [tailAt_mul]
  exact pair_expand (hf.tail i) (hq.tail i) ((hp.tail i).cat hf) ((hg.tail i).cat hq)

theorem cross_step (hp : Fast p) (hq : Fast q) (hf : Fast f) (hg : Fast g) :
    pair 1 (p ⋆ᵣ f) (g ⋆ᵣ q) =
    p [] * pair 1 f (g ⋆ᵣ q) +
    g [] * pair 1 (p ⋆ᵣ f) q - p [] * g [] * pair 1 f q +
    pair 1 (tailAt false p ⋆ᵣ f) (tailAt false g ⋆ᵣ q) +
    pair 1 (tailAt true p ⋆ᵣ f) (tailAt true g ⋆ᵣ q) := by
  rw [pair_bits (hp.cat hf) (hg.cat hq),
    cross_bit hp hq hf hg,cross_bit hp hq hf hg,
    pair_bits hf (hg.cat hq),pair_bits (hp.cat hf) hq,pair_bits hf hq]
  simp only [mul]
  ring

theorem pair_peel {n : ℕ} (hf : Stops n f) (g q : Series) :
    pair 1 f (g ⋆ᵣ q) = pair 1 g (peel true (reflected q) f) := by
  rw [along_one hf,adjoint_right hf,← along_one (hf.peeling _ _),pair_comm]

theorem pair_reduce {n : ℕ} (hg : Stops (n+1) g) (p f : Series) :
    pair 1 (peel false p g) f = p [] * pair 1 g f +
      pair 1 (peel false (tailAt false p) (tailAt false g)) f +
      pair 1 (peel false (tailAt true p) (tailAt true g)) f := by
  rw [along_one (hg.peeling _ _),hg.next,add_along,add_along,smul_along,
    ((hg.bit false false).peeling _ _).lower,((hg.bit false true).peeling _ _).lower,
    ← along_one hg,← along_one ((hg.bit false false).peeling _ _),
    ← along_one ((hg.bit false true).peeling _ _)]
  rfl

end
end Theory.KitaevCut.Renewal.Ends
