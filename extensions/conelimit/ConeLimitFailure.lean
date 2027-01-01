import ConeLimitResponse

/-!
# Finite obstructions to coefficient tests on the whole cone
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Theory.KitaevPauli.Ring.ConeLimit
open InverseCone ConeWeights ConeSquare KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}

theorem trial_negative (hn : 10^10 ≤ ((n+3:ℕ):ℝ)) (he : 10^10 ≤ 2 * ringE (5/11) n) :
    form (5/11) (trial (n+3)) < -(3/10) * nsq (trial (n+3)) := by
  let u := trial (n+3)
  have h1 := (abs_le.mp (trial_energy (Or.inl rfl) hn)).2
  have h2 := (abs_le.mp (trial_energy (Or.inr rfl) hn)).1
  have h3 := (abs_le.mp (product_pairing (Or.inl rfl) _ (response_small he u))).1
  have eq : (star (response (5/11) u) ⬝ᵥ u).re = form (5/11) u := by
    rw [form,star_dotProduct (response (5/11) u) u,Complex.star_def,Complex.conj_re]
  change _ ≤ _ - _ * (star (response (5/11) u) ⬝ᵥ u).re at h3
  rw [eq,means.1] at h3
  rw [means.1] at h1
  rw [means.2] at h2
  have h4 := response_energy u
  have hN : 0 < ((n+3:ℕ):ℝ) := by positivity
  have h5 := mul_pos hN (trial_pos (n+3))
  apply lt_of_mul_lt_mul_left _ hN.le
  dsimp only [u] at h3 h4
  linarith only [h1,h2,h3,h4,h5]

theorem accepts_trial (h : Certificate n) (hb : β ∈ Ioo (0:ℝ) (1/2)) :
    0 ≤ form β (trial (n+3)) := by
  obtain ⟨ι,fi,de,label,A,C,d,m,hL,hA,hC,hD⟩ := h
  obtain ⟨v,hv,e⟩ := trial_lift hL
  rw [e]
  exact form_fit hA hC hD hb hv

theorem plain_implies (h : ConeWeights.Valid n) : Certificate n := by
  obtain ⟨ι,fi,de,label,A,C,d,m,hL,hA,hC,hD⟩ := h
  exact ⟨ι,fi,de,label,A,C,d,m,hL,hA,hC,fun j hj => fits_of_plain (hD j hj)⟩

theorem finite_limit (hn : 10^10 ≤ ((n+3:ℕ):ℝ)) (he : 10^10 ≤ 2 * ringE (5/11) n) :
    ¬ Certificate n := by
  intro h
  have h1 := trial_negative hn he
  have h2 := accepts_trial (β := 5/11) h (by constructor <;> norm_num)
  linarith only [h1,h2,trial_pos (n+3)]

end
end Theory.KitaevPauli.Ring.ConeLimit
