import InsetJointMemory

/-!
# The single squared difference at the cut

After reversing the first word both strict tails are initial runs.
The two contributions at run length zero cancel each other in the
part carrying epsilon.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

variable {s t e C : ℝ} {f g : Series} {K : Field}

theorem price (e s t : ℝ) (hf : Decays f) (hg : Decays g) (u v : Word) :
    loss e s t f g u v =
      (output e (initial u) (initial v) (sample s f u * sample t g v)
        (rest s f u * sample t g v) (sample s f u * rest t g v)
        (sample s f u * previous t g v))^2 / weight (initial u + initial v) := by
  simp only [loss,cost,width,left,right,List.reverse_reverse,List.length_reverse]
  congr 1
  apply Eq.trans (congrArg (fun x : ℝ => x^2) (show
    s^u.length * t^v.length * coefficient e (reflected f) g (u.reverse,v) =
      -output e (initial u) (initial v) (sample s f u * sample t g v)
        (rest s f u * sample t g v) (sample s f u * rest t g v)
        (sample s f u * previous t g v) from ?_))
  · exact neg_sq _
  simp only [coefficient,rightRun,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    projected,Inset.Storage.reflected_run,output]
  rw [strip_left hf u,strip_left hg v]
  have hv : (if initial v = 0 then 0 else 2*(sample s f u * previous t g v)) =
      2*(sample s f u * previous t g v) := by
    split
    · rename_i h
      simp [prior_zero t g h]
    · rfl
  rw [hv]
  by_cases hu : initial u = 0 <;>
    simp only [hu,↓reduceIte,previous,sample,rest,reflected,List.reverse_reverse] <;> ring

theorem Storage.step (h : Storage K e C) (hs : s ∈ Radius) (ht : t ∈ Radius)
    (hf : Decays f) (hg : Decays g) (u v : Word) :
    loss e s t f g u v ≤ C * (point s f u * point t g v) +
      (firstValue K s t f g (false::u) v - firstValue K s t f g u v) +
      (lastValue K s t f g u (false::v) - lastValue K s t f g u v) := by
  rw [price e s t hf hg,alpha_step K s t hf,beta_step K s t f hg]
  have hh := h.localBound hs ht (initial u) (initial v) (sample s f u * sample t g v)
    (rest s f u * sample t g v) (sample s f u * rest t g v) (sample s f u * previous t g v)
  rw [jump,mul_pow (sample s f u) (sample t g v)] at hh
  exact hh

end
end Theory.KitaevCut.Inset.Joint
