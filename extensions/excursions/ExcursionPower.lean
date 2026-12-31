import ExcursionContraction

/-!
# Convergence to the simple leading eigenspace

The vacuum iteration retains a fixed projection onto the leading vector.
Dissipation forces every cluster point into the leading eigenspace.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Excursions
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Susceptibility
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

theorem power_limit (hs : Aᵀ = A) (hp : ∀ v, 0 ≤ v ⬝ᵥ (A *ᵥ v)) (ha : 0 < a)
    (hb : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ a * (v ⬝ᵥ v)) {f : ι → ℝ}
    (hf : A *ᵥ f = a • f) {X : ℕ → ι → ℝ}
    (he : ∀ i, A *ᵥ X i = a • X (i+1))
    (h₀ : X 0 ⬝ᵥ X 0 ≤ 1)
    (hu : ∀ v, A *ᵥ v = a • v → f ⬝ᵥ v = f ⬝ᵥ X 0 → v = (f ⬝ᵥ X 0) • f) :
    Tendsto X atTop (𝓝 ((f ⬝ᵥ X 0) • f)) := by
  have hr (i : ℕ) : f ⬝ᵥ X i = f ⬝ᵥ X 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have h := symm_dot hs f (X i)
      rw [he,hf,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,ih] at h
      exact mul_left_cancel₀ ha.ne' h
  let E := fun i => X i ⬝ᵥ X i
  let D := fun i => X i - X (i+1)
  have hd (i : ℕ) : D i ⬝ᵥ D i ≤ E i - E (i+1) :=
    dissipation hs hp ha hb (he i)
  have hm : Antitone E := antitone_nat_of_succ_le fun i =>
    sub_nonneg.mp ((dot_self_nonneg _).trans (hd i))
  have hl := tendsto_atTop_ciInf hm
    (show BddBelow (range E) from ⟨0,by rintro _ ⟨i,rfl⟩; exact dot_self_nonneg _⟩)
  have hdiff := hl.sub (hl.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at hdiff
  have hdlim : Tendsto (fun i => D i ⬝ᵥ D i) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
      (fun _ => dot_self_nonneg _) hd
  have hbox (i : ℕ) (j : ι) : X i j ∈ Icc (-1:ℝ) 1 := by
    have hj := (component (X i) j).trans ((hm (Nat.zero_le i)).trans h₀)
    exact ⟨by nlinarith only [hj],by nlinarith only [hj]⟩
  apply (isCompact_Icc (a := fun _ : ι => (-1:ℝ)) (b := fun _ => 1)
    ).tendsto_nhds_of_unique_mapClusterPt
  · exact Eventually.of_forall fun i =>
      ⟨fun j => (hbox i j).1,fun j => (hbox i j).2⟩
  intro v _ hc
  obtain ⟨R,hv,ht⟩ := hc.exists_seq_tendsto
  apply hu v
  · have hl' := (mulVec_limit (tendsto_const_nhds (x := A)) hv).sub
      ((tendsto_const_nhds (x := a)).smul hv)
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    have hz := (tendsto_const_nhds (x := a*a)).mul (hdlim.comp ht)
    rw [mul_zero] at hz
    refine tendsto_nhds_unique_of_eventuallyEq (dot_limit hl' hl') hz ?_
    refine Eventually.of_forall fun i => ?_
    simp only [Function.comp_apply,D,he,← smul_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul]
    rw [← neg_sub (X (R i)) (X (R i + 1)),neg_dotProduct,dotProduct_neg,neg_neg,mul_assoc]
  · exact tendsto_nhds_unique_of_eventuallyEq (dot_limit tendsto_const_nhds hv)
      tendsto_const_nhds (Eventually.of_forall fun i => hr (R i))

end
end Theory.KitaevCut.Excursions
