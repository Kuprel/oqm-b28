import RenewalGroups

/-!
# The base stability test suffices for the whole residual

The only numerical contraction needed is for the two original
transition matrices. No bound on the size of the couplings between
blocks appears in the conclusion.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Machine
open Slots
noncomputable section

variable {E : Type} [NormedAddCommGroup E]

theorem square_young {δ : ℝ} (hδ : 0 < δ) (x y : E) :
    ‖x+y‖^2 ≤ (1+δ)*‖x‖^2 + (1+1/δ)*‖y‖^2 := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2)
  apply le_of_mul_le_mul_left _ hδ
  have hh : δ*(1+1/δ) = δ+1 := by field_simp
  rw [_root_.mul_add, ← mul_assoc δ (1+1/δ), hh]
  linarith [sq_nonneg (δ*‖x‖-‖y‖)]

namespace Model

variable [NormedSpace ℝ E] {M : Model E} {θ r δ : ℝ} (e : ℝ)

theorem front_cost (h : Contracts M.step r θ) (z : Slots E) :
    push (M.next e) r groupA z ≤ θ*z.groupA := by
  have ha := h z.prefixRow
  have hb := h z.splitRow
  simp only [groupA,push,step,next,norm_neg] at ha hb ⊢
  linarith

variable [FiniteDimensional ℝ E]

theorem final_cost (ht : θ < 1) (h : Contracts M.step r θ) (hd : 0 < δ) :
    Majorized (fun z => push (M.next e) r groupC z - (θ+δ)*z.groupC) source := by
  have h0 := M.injection_bound e false
  have h1 := M.injection_bound e true
  apply (((h0.add h1).scale (sq_nonneg r)).scale
    (show 0 ≤ 1+1/δ by positivity)).weaken
  intro z
  have hx := square_young hd (M.T false z.finalRow) (M.injection e false z)
  have hy := square_young hd (M.T true z.finalRow) (M.injection e true z)
  have hb := mul_le_mul_of_nonneg_left (h z.finalRow) (show 0 ≤ 1+δ by positivity)
  simp only [push,groupC,M.injected,step] at hb ⊢
  have hf : (1+δ)*θ ≤ θ+δ := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hf (sq_nonneg ‖z.finalRow‖),
    mul_le_mul_of_nonneg_left (add_le_add hx hy) (sq_nonneg r)]

/-- The growth condition is automatic for finite quadratic forms. -/
def Below (X : Slots E → ℝ) :=
  Majorized (fun z => -X z) (fun z => z.groupA+z.groupB+z.groupC)

theorem full_storage {X : Slots E → ℝ} (h0 : 0 ≤ θ) (ht : θ < 1)
    (h : Contracts M.step r θ) (hx : Below X)
    (hs : ∀ z, M.endValue e z ^ 2 + push (M.next e) r X z ≤ X z) :
    Storage (M.next e) r (M.endValue e) X := by
  let δ := (1-θ)/2
  have hd : 0 < δ := by unfold δ; linarith
  have hm : θ+δ < 1 := by unfold δ; linarith
  exact cascade (add_nonneg h0 hd.le) hm posA posB posC hs hx
    (fun z => (front_cost e h z).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd.le) (posA z)))
    (M.delay_bound e r) (final_cost e ht h hd)

theorem residual_bound {X : Slots E → ℝ} {R : ℝ}
    (hr : 1 < r) (he : M.Ends) (h0 : 0 ≤ θ) (ht : θ < 1)
    (h : Contracts M.step r θ) (hx : Below X)
    (hs : ∀ z, M.endValue e z ^ 2 + push (M.next e) r X z ≤ X z)
    (hp : 0 ≤ R) (hb : X (M.initial e) ≤ R^2) :
    AtMost r R (G e M.W) :=
  M.small e hr (stable ht h) he (full_storage e h0 ht h hx hs) hp hb

end Model
end
end Theory.KitaevCut.Renewal.Machine
