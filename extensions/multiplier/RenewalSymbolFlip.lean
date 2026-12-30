import RenewalSymbolList

/-!
# Exchanging parity on the nonempty words

Each nonzero term changes parity if the four end signs multiply to
minus one. A final output projection removes the vacant coordinate.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Galerkin Transfer
noncomputable section

variable {r s t : ℝ} {u p q : Series} {n : ℕ}

theorem Pure.scalar (hu : Pure s u) (a : ℝ) : Pure s (a • u) := by
  unfold Pure at *
  rw [grade_smul,hu,smul_comm]

theorem Pure.masked (hu : Pure s u) (m : Word → Bool) : Pure s (mask m u) := by
  funext w
  by_cases hw : m w <;> simp [grade,mask,hw,hu.at_word]

theorem odd_ends (hr : r ≠ 0) (hp : Pure s p) (hq : Pure t q)
    (hu : Stops n u) (hs : Pure (-1) u) :
    Pure (-(s*t)) (ends r p q u) := by
  funext w
  by_cases hw : ends r p q u w = 0
  · simp [grade,hw]
  have he : along n (coord r u) (p ⋆ᵣ letter w ⋆ᵣ q) ≠ 0 := by
    rw [← ends_eq hu,coord]
    exact mul_ne_zero (pow_ne_zero _ hr) hw
  have h1 := (hs.weight r).agree (hp.conv ((Pure.letter w).conv hq)) n he
  have h2 : sign w = -(s*t) := by
    have hk := congrArg (fun a : ℝ => a * sign w) h1
    have hl := congrArg (fun a : ℝ => a * (s*t)) (sign_square w)
    linarith only [hk,hl]
  simp only [grade,h2,Pi.smul_apply,smul_eq_mul]

def Part.Flips (z : Part) : Prop := z.coeff = 0 ∨
  ∃ s t a b : ℝ, Pure s z.inputL ∧ Pure t z.inputR ∧ Pure a z.outputL ∧ Pure b z.outputR ∧
    s*t*a*b = -1

theorem Part.Flips.even {z : Part} (h : z.Flips) (hr : r ≠ 0)
    (hu : Stops n u) (hs : Pure (-1) u) :
    grade ((z.scaled r).act u) = (z.scaled r).act u := by
  rcases h with h0|⟨s,t,a,b,hp,hq,ha,hb,h₁⟩
  · simp [Part.scaled,term,Term.act,h0]
  have h2 := ((ha.weight r⁻¹).conv
    (((odd_ends hr hp hq hu hs).masked z.middle).conv (hb.weight r⁻¹))).scalar z.coeff
  unfold Pure at h2
  rw [show a * (-(s*t) * b) = 1 by linarith only [h₁],one_smul] at h2
  exact h2

theorem grade_sum {K : Type} (z : K → Series) (S : Finset K) :
    grade (∑ i ∈ S, z i) = ∑ i ∈ S, grade (z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,grade_add,ih]

theorem exchanges_list (hr : r ≠ 0) {K : Type} [Fintype K] {z : K → Part}
    (h : ∀ i, (z i).Flips) : Exchanges (operator r cutGate z).act := by
  intro j u hu hs
  rw [act_sum]
  have ho : Pure (-1) u := by simp [Pure,hs]
  have hh : Stops (depth j) u := hu
  constructor
  · suffices ht : Pure 1 (∑ i, ((z i).scaled r).act (mask cutGate u)) by
      exact (ht.masked cutGate).trans (one_smul _ _)
    unfold Pure
    rw [one_smul,grade_sum]
    exact Finset.sum_congr rfl (fun i _ => (h i).even hr (hh.masked _) (ho.masked _))
  · simp [mask,cutGate]

end
end Theory.KitaevCut.Renewal.Ends
