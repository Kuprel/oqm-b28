import RenewalPeel

/-!
# Two-ended substitutions and finite-rank corrections

A term removes two ends without overlap, tests the remaining middle,
and concatenates two fixed outputs. Keeping every middle gives the
ordinary two-ended action. Keeping only the empty middle gives the
finite-rank part. Masks at the input and output can remove the empty
coordinate as well.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Transfer
open Galerkin Finset
noncomputable section

def mask (P : Word → Bool) (u : Series) : Series := fun w => if P w then u w else 0

theorem mask_size (P : Word → Bool) (u : Series) (n : ℕ) :
    size n (mask P u) ≤ size n u := by
  apply Real.sqrt_le_sqrt
  unfold mass
  apply sum_le_sum
  intro i _
  unfold layer mask
  split
  · exact le_rfl
  · simpa using sq_nonneg (u (word n i))

theorem regular_mask {r : ℝ} (hr : 0 < r) (P : Word → Bool) : Regular r (mask P) := by
  filter_upwards [lt_mem_nhds hr] with t ht
  refine ⟨⟨1,by norm_num,?_⟩,?_⟩
  · intro u c _ hu n
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left (mask_size ..) (pow_nonneg ht.le _)).trans (hu n)
  · intro u v a _ _
    funext w
    simp only [mask,Pi.sub_apply,Pi.smul_apply]
    split <;> simp

structure Term where
  coeff : ℝ
  removeLeft : Series
  removeRight : Series
  addLeft : Series
  addRight : Series
  middle : Word → Bool

def Term.act (z : Term) (u : Series) : Series :=
  z.coeff • (z.addLeft ⋆ᵣ mask z.middle
    (peel true z.removeRight (peel false z.removeLeft u)) ⋆ᵣ z.addRight)

structure Term.Decay (r : ℝ) (z : Term) : Prop where
  leftIn : Margin r⁻¹ z.removeLeft
  rightIn : Margin r⁻¹ z.removeRight
  leftOut : Margin r z.addLeft
  rightOut : Margin r z.addRight

variable {r : ℝ}

theorem Term.regular {z : Term} (hz : z.Decay r) (hr : 1 < r) : Regular r z.act := by
  have h0 : 0 < r := by linarith
  have h1 := (regular_peel hr true hz.rightIn).comp (regular_peel hr false hz.leftIn)
  have h2 := (regular_mask h0 z.middle).comp h1
  have h3 := (regular_right hr hz.rightOut).comp h2
  exact ((regular_left hr hz.leftOut).comp h3).smul _

structure Symbol where
  count : ℕ
  terms : Fin count → Term
  input : Word → Bool
  output : Word → Bool

def Symbol.act (A : Symbol) (u : Series) :=
  mask A.output (∑ i, (A.terms i).act (mask A.input u))

def Symbol.Decay (r : ℝ) (A : Symbol) := ∀ i, (A.terms i).Decay r

theorem Symbol.regular {A : Symbol} (ha : A.Decay r) (hr : 1 < r) : Regular r A.act := by
  have h0 : 0 < r := by linarith
  have hh := Regular.sum univ (fun i => (A.terms i).act) h0 (fun i _ => Term.regular (ha i) hr)
  exact (regular_mask h0 A.output).comp (hh.comp (regular_mask h0 A.input))

end
end Theory.KitaevCut.Renewal.Transfer
