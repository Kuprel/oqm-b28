import HarnackRadius

/-!
# The estimate at a site from two sites to its right
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Harnack
open Matrix Join Set Splice Boundary Propagation
open scoped Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {A B E F G : Mat n} {u v f : Cube n → ℝ}

def Comparison (t : ℝ) (A F : Mat n) (u : Cube n → ℝ) : Prop :=
  ∃ v, u ≤ v ∧ v ≤ (radius t ^ 4) • u ∧ Above (A+power t • F) v (budget t)

def Envelope (t : ℝ) (A E G : Mat n) :=
  A+(4:ℝ) • (E+G)+shift t • 1

theorem envelope_le (ht : 0 < t) (A : Mat n) (hE : Entries E) (hG : Entries G) :
    Order A (Envelope t A E G) := by
  intro i j
  have h : 0 ≤ (4:ℝ)*(E+G) i j := mul_nonneg (by norm_num) (hE.add hG i j)
  have k := mul_nonneg (shift_pos ht).le (one_pos n i j)
  simp only [Envelope,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at *
  linarith only [h,k]

theorem envelope_above (ht : 0 < t) (hE : Entries E) (hG : Entries G)
    (he : Minor A E (2*t)) (hf : Minor A G (2*t))
    (hu : ∀ i, 0 < u i) (hg : A *ᵥ u = 0)
    (pe : Comparison t A E u) (pg : Comparison t A G u) :
    ∃ v, u ≤ v ∧ v ≤ radius t • u ∧ Above (Envelope t A E G) v (cost t) := by
  obtain ⟨v,hv,h1,h2⟩ := pe
  obtain ⟨w,hw,g1,g2⟩ := pg
  obtain ⟨l,r⟩ := mix_bounds (radius_pos ht) hu hv hw h1 g1
  exact ⟨_,l,r,(mix_above ht hE hG he hf hu hv hw hg h2 g2).shifted _⟩

theorem step (ht : 0 < t) (hF : Entries F) (hs : F*F = 1) (ha : Minor A F (2*t))
    (hE : Entries E) (hG : Entries G) (he : Minor A E (2*t)) (hf : Minor A G (2*t))
    (hm : Order (F*A*F) (Envelope t A E G))
    (hu : ∀ i, 0 < u i) (hg : A *ᵥ u = 0)
    (pe : Comparison t A E u) (pg : Comparison t A G u) :
    Comparison t A F u ∧ F *ᵥ u ≤ ratio t • u := by
  obtain ⟨v,hv,h1,h2⟩ := envelope_above ht hE hG he hf hu hg pe pg
  have pv : 0 ≤ v := fun i => (hu i).le.trans (hv i)
  have k := (h2.mono hm pv).conjugate hF hs
  have l := shifted_ineq ht hF hs ha hu hg hv h1 k
  have r := h2.mono (envelope_le ht A hE hG) pv
  have H : 0 ≤ F *ᵥ v := fun i => dotProduct_nonneg_of_nonneg (hF i) pv
  have hvf : u ≤ v + F *ᵥ v := hv.trans (le_add_of_nonneg_right H)
  refine ⟨⟨_,hvf,shifted_size ht hF hu h1 l,(r.add_one k).raise (add_nonneg pv H) ht ?_⟩,l⟩
  rw [mulVec_add,mulVec_mulVec,hs,one_mulVec,add_comm]

theorem comparison_id (ht : 0 < t) (hu : ∀ i, 0 < u i) (hg : A *ᵥ u = 0) :
    Comparison t A 1 u ∧ (1 : Mat n) *ᵥ u ≤ ratio t • u := by
  have hr := radius_two ht
  have h : 1 ≤ radius t ^ 2 := by nlinarith
  have m : 1 ≤ radius t ^ 4 := by nlinarith
  have k : 0 ≤ u := fun i => (hu i).le
  have w : Above A u (cost t) := fun i => by
    rw [hg,Pi.zero_apply];exact mul_nonneg (cost_pos ht).le (hu i).le
  exact ⟨⟨u,le_rfl,le_smul_of_one_le_left k m,w.raise k ht (one_mulVec _)⟩,
    (one_mulVec u).le.trans (le_smul_of_one_le_left k h)⟩

theorem directional (ht : 0 < t) (f : ℕ → Mat n)
    (hend : ∀ i, m ≤ i → f i = 1)
    (he : ∀ i, Entries (f i)) (hs : ∀ i, f i * f i = 1) (ha : ∀ i, Minor A (f i) (2*t))
    (hm : ∀ i, i < m → Order (f i*A*f i) (Envelope t A (f (i+1)) (f (i+2))))
    (hu : ∀ i, 0 < u i) (hg : A *ᵥ u = 0) (i : ℕ) :
    Comparison t A (f i) u ∧ f i *ᵥ u ≤ ratio t • u := by
  suffices h : ∀ k j : ℕ, m ≤ j+k → Comparison t A (f j) u ∧ f j *ᵥ u ≤ ratio t • u from
    h m i (by omega)
  intro k
  induction k with
  | zero =>
    intro j hj
    rw [hend j (by omega)]
    exact comparison_id ht hu hg
  | succ k ih =>
    intro j hj
    by_cases h : m ≤ j
    · rw [hend j h]
      exact comparison_id ht hu hg
    · exact step ht (he j) (hs j) (ha j) (he _) (he _) (ha _) (ha _) (hm j (by omega)) hu hg
        (ih (j+1) (by omega)).1 (ih (j+2) (by omega)).1

end
end Theory.KitaevCut.Harnack
