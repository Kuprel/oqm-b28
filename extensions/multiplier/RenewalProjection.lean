import RenewalJointPair

/-!
# The vacancy projection on even inputs

An even, nonempty input has no vacant output under an odd multiplier.
Consequently its overlap with the product of the two one-sided
operators can be computed without either outer projection.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Galerkin Transfer
noncomputable section

variable {r : ℝ} {n : ℕ} {u : Series}

theorem Pure.at_nil {f : Series} {s : ℝ} (hf : Pure s f) (h : f [] ≠ 0) : s = 1 := by
  apply mul_right_cancel₀ h
  exact (hf.at_word []).symm

theorem Part.Flips.vacancy {z : Part} (h : z.Flips) (hu : Stops n u)
    (hs : Step u) (r : ℝ) : (z.scaled r).act u [] = 0 := by
  rcases h with h0|⟨s,t,a,b,hp,hq,ha,hb,h₁⟩
  · simp [Part.scaled,term,Term.act,h0]
  have hh : Pure 1 u := by simp [Pure,hs.even]
  by_cases hA : z.outputL [] = 0
  · simp [Part.scaled,term,Term.act,coord,hA]
  by_cases hB : z.outputR [] = 0
  · simp [Part.scaled,term,Term.act,coord,hB]
  have he : ends r z.inputL z.inputR u [] = 0 := by
    by_contra hne
    have ht : branch n r u z.inputL z.inputR [] ≠ 0 := by
      rw [branch,← ends_eq hu]
      simpa [coord] using hne
    have hj := (hh.weight r).agree (hp.conv ((Pure.letter []).conv hq)) n ht
    rw [ha.at_nil hA,hb.at_nil hB] at h₁
    simp only [sign,one_mul] at hj
    linarith only [hj,h₁]
  change (z.coeff • (coord r⁻¹ z.outputL ⋆ᵣ
    mask z.middle (ends r z.inputL z.inputR u) ⋆ᵣ coord r⁻¹ z.outputR)) [] = _
  simp [mask,he]

variable {I J : Type} [Fintype I] [Fintype J] {p : I → Series} {q : J → Series}
variable {σ : I → ℝ} {τ : J → ℝ} {T C : Joint I J}

theorem no_projection (hu : Stops n u) (hs : Step u) (r : ℝ)
    (hp : ∀ i, Pure (σ i) (p i)) (hq : ∀ j, Pure (τ j) (q j))
    (ht : switch σ τ T) (hc : switch σ τ C) :
    (multiplier r p q T C).act u = action r p q T C u := by
  rw [multiplier,act_sum,mask_cut hs.empty]
  apply mask_cut
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  rintro ⟨e,x,y⟩ _
  apply Part.Flips.vacancy _ hu hs
  by_cases hh : (jointPart p q T C (e,x,y)).coeff = 0
  · exact Or.inl hh
  · refine Or.inr ⟨_,_,_,_,hp y.1,hq y.2,hp x.1,hq x.2,?_⟩
    cases e
    · exact ht x y hh
    · exact hc x y hh

end
end Theory.KitaevCut.Renewal.Ends
