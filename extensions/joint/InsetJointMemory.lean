import InsetJointStates

/-!
# Evaluating the two storage functions before and after a zero
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

variable {s t : ℝ} {f g : Series} {u v : Word}

theorem projected (f : Series) (u : Word) :
    proj (reflected f) u.reverse = if initial u = 0 then f u else 0 := by
  cases u with
  | nil => simp [proj,initial,reflected]
  | cons c u =>
    have h0 : empty (c :: u).reverse = 0 := by
      cases h : (c :: u).reverse with
      | nil => simp at h
      | cons => rfl
    simp only [proj,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h0]
    cases c <;> simp [endOne,initial,reflected]

theorem prior_zero (t : ℝ) (g : Series) (hv : initial v = 0) : previous t g v = 0 := by
  cases v with
  | nil => simp [previous,sample,x]
  | cons c v =>
    cases c
    · simp [initial] at hv
    · simp [previous,sample,x_mul,put]

theorem prior_next (t : ℝ) (g : Series) (v : Word) :
    previous t g (false::v) = t * sample t g v := by
  simp only [previous,sample,List.length_cons,pow_succ,x_mul,put,↓reduceIte]
  ring

theorem sample_rest (s : ℝ) (hf : Decays f) (u : Word) :
    sample s (leftRun f) u = sample s f u + rest s f u := by
  unfold sample rest
  rw [strip_left hf u,_root_.mul_add]

theorem sample_step (s : ℝ) (f : Series) (u : Word) :
    sample s (leftRun f) (false::u) = s * rest s f u := by
  simp only [sample,rest,List.length_cons,pow_succ]
  ring

theorem alpha_step (K : Field) (s t : ℝ) (hf : Decays f) (g : Series) (u v : Word) :
    firstValue K s t f g (false::u) v - firstValue K s t f g u v =
      s^2 * K.A (initial u+1) (initial v) * (rest s f u * sample t g v)^2 -
      K.A (initial u) (initial v) *
        (sample s f u * sample t g v + rest s f u * sample t g v)^2 := by
  simp only [firstValue,initial,sample_step,sample_rest s hf u]
  ring

theorem beta_step (K : Field) (s t : ℝ) (f : Series) (hg : Decays g) (u v : Word) :
    lastValue K s t f g u (false::v) - lastValue K s t f g u v =
      t^2 * (K.B (initial u) (initial v+1)).eval
        (sample s f u * rest t g v) (sample s f u * sample t g v) -
      (K.B (initial u) (initial v)).eval
        (sample s f u * sample t g v + sample s f u * rest t g v)
        (sample s f u * previous t g v) := by
  simp only [lastValue,initial,sample_step,prior_next,sample_rest t hg v,Form.eval]
  ring

end
end Theory.KitaevCut.Inset.Joint
