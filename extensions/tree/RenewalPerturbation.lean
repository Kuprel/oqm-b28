import RenewalGainModel

/-!
# A derivative perturbation from local tests

Both gains act on the difference between the starting and auxiliary
series. The same model, including its solutions for the two zero runs,
supplies the columns in the two orientations.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Tree
open Galerkin
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Machine.Model E} {e r K : ℝ} {j : ℕ} {u V W : Series}

def Gains (M : Machine.Model E) (e r K : ℝ) :=
  ∃ (hr : 1 < r) (hs : M.Stable r) (he : M.Ends) (l t : ℝ)
    (S : Machine.Column E → ℝ → ℝ → ℝ → ℝ) (T : Bool → E → ℝ → ℝ → ℝ),
    0 ≤ l ∧ 0 ≤ t ∧ l + t ≤ K ∧
    LeftTest (leftColumn hr hs he) e r l S ∧
    RightTest (rightColumn hr hs he) e r t T

theorem Gains.bound (h : Gains M e r K) (hw : Weighted r W) (hf : M.W = W - V)
    (hu : Short j u) (h0 : u [] = 0) :
    AtMost r (K * amp r u) (derivG e V u - derivG e W u) := by
  obtain ⟨hr,hs,he,l,t,S,T,hl,ht,hk,hL,hR⟩ := h
  have hr0 : 0 ≤ r := by linarith
  have hb := amp_ball (hu.weighted r)
  have ha := ((hL.gain hl hu hb).add (hR.gain ht hu h0 hb) hr0).neg
  have hv : Weighted r V := by
    have hz := wsub hr0 hw hs.main_weight
    rwa [hf, sub_sub_cancel] at hz
  have ha' := derivG_change e u (hv.decay hr) (hs.main_weight.decay hr)
  have hh : V + M.W = W := by rw [hf]; abel
  rw [hh] at ha'
  rw [ha', sub_add_cancel_left]
  apply ha.enlarge
  rw [← _root_.add_mul]
  exact mul_le_mul_of_nonneg_right hk (amp_nonneg _ _)

variable [FiniteDimensional ℝ E]

/-- A finite contraction and the two scalar identities for the zero
runs are sufficient for the stability field of both gain tests. -/
theorem from_model (hr : 1 < r) (hc : M.Contraction r) (he : M.Ends)
    {l t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) (hk : l+t ≤ K)
    (h : ∀ hs : M.Stable r, ∃ S T,
      LeftTest (leftColumn hr hs he) e r l S ∧
      RightTest (rightColumn hr hs he) e r t T) :
    Gains M e r K := by
  obtain ⟨θ,_,hθ,hc⟩ := hc
  have hs := Machine.Model.stable hθ hc
  obtain ⟨S,T,hL,hR⟩ := h hs
  exact ⟨hr,hs,he,l,t,S,T,hl,ht,hk,hL,hR⟩

def Difference (e r K : ℝ) (W V : Series) :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (M : Machine.Model E), M.W = W-V ∧ Gains M e r K

theorem Difference.bound (h : Difference e r K W V) (hw : Weighted r W)
    (hu : Short j u) (h0 : u [] = 0) :
    AtMost r (K * amp r u) (derivG e V u - derivG e W u) := by
  obtain ⟨E,g,s,d,M,hf,hg⟩ := h
  exact hg.bound hw hf hu h0

end
end Theory.KitaevCut.Renewal.Tree
