import PackFormPoint

/-! Strict positivity throughout a segment of parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.PackForm
open KinkMatrix Matrix Finset Join KitaevLimit Theory.KitaevCut.Localization
noncomputable section

variable {n i j m k : ℕ} {a b : ℤ}

open Kink ReflectCut
variable {d : ℕ} {s t : ℝ}

def goalForm (s t : ℝ) (b : ℤ) (T : ZM n n) (A B : Point n k d) (x : V n) : ℝ :=
  (factor:ℝ) * bil x T x +
  b * value s t A.form B.form (atPoint s t A.src B.src x) -
  8 * value s t A.form B.form (atPoint s t A.dst B.dst x)

theorem assemble (A B : Point n k d) (b : ℤ) (T : ZM n n) (x : V n)
    (h : s+t = 1) :
    goalForm s t b T A B x - 8 * value s t A.mult B.mult (atPoint s t A.test B.test x) =
      s^3 * bil x (term b T A A A) x +
      s^2*t * bil x (middle b T A B) x +
      s*t^2 * bil x (middle b T B A) x +
      t^3 * bil x (term b T B B B) x := by
  have hx : (factor:ℝ) * bil x T x = (s+t)^3 * ((factor:ℝ) * bil x T x) := by
    rw [h,one_pow,one_mul]
  rw [goalForm,hx]
  simp only [middle,term,p_plus,p_sub,p_scale,Int.cast_ofNat,compress,value,atPoint,distrib]
  ring

theorem conclude {A B : Point n k d} {T : ZM n n} (h : Good b T A B)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t = 1) (x : V n) (hx : ∃ i, 0 < x i)
    (hw : ∀ i, 0 ≤ atPoint s t A.test B.test x i) : 0 < goalForm s t b T A B x := by
  obtain ⟨ha,hb,hm⟩ := h
  obtain ⟨p,q,r,d⟩ := hm x hx
  have hp := cubic p q r d hs ht he
  rw [← assemble _ _ _ _ _ he] at hp
  exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (value_nn ha hb hs ht hw)).trans_lt
    (sub_pos.mp hp)

end
end Theory.KitaevCut.PackForm
