import InsetArchRows

/-!
# Charge and mask coefficients in the front strip
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Arch.Ready
open Board Metal Ends Ends.Line Ends.Line.Rim Matrix
noncomputable section
variable {x : Arch} (h : x.Ready)
include h

theorem impulse (d : Bool) :
    Near x.small x.big (x.impulse d) rate (x.model.impulse d) (1/2^180) := by
  have hx := h.base (!d)
  have hy := (h.AA (!d)).put_cols (x.small.loc_ap x.aux x.a.left false) (by norm_num)
  have ht := h.Two.put_cols (x.small.loc_ap x.aux x.a.left false) (by norm_num)
  have hk := (h.AA true).put_cols (x.small.loc_ap x.aux x.a.left true) (by norm_num)
  have hr : 0 < (100000:ℕ) := by decide
  have he : ((212766:ℤ):ℝ)/(100000:ℕ) = Rotor.eps.val+2 := by norm_num [Rotor.eps,Coef.val]
  have he' : ((12766:ℤ):ℝ)/(100000:ℕ) = Rotor.eps.val := by norm_num [Rotor.eps,Coef.val]
  have h2 : ((200000:ℤ):ℝ)/(100000:ℕ) = 2 := by norm_num
  simp only [Arch.impulse,model,Rotor.spec,Spec.impulse]
  apply choose_near
  · have hs := (((hx.smul 212766 hr).sub (hy.smul 200000 hr)).shade
      (s := x.a.s)).mult (if d then 1 else -1)
    have hj : ((if d then 1 else -1:ℤ):ℝ) = -sign [d] := by cases d <;> norm_num [sign]
    rw [hj,h2,he] at hs
    apply hs.widen
    cases d <;> norm_num [Rotor.eps,Coef.val,sign]
  · have hz := ((ht.add hk).smul 200000 hr)
    rw [h2] at hz
    have hc := hx.smul 12766 hr
    rw [he'] at hc
    have hw := choose_near d hz ((Near.blank x.small x.big
      (Nat.mul_pos scale_pos hr)).widen (by positivity))
    apply ((hc.sub hw).shade (s := x.a.s)).negative.widen
    norm_num [Rotor.eps,Coef.val]

theorem push (d : Bool) :
    Near x.small x.big (x.push d) rate (x.model.extension d) (1/2^149) := by
  have ha := (h.A d).put_cols (x.small.loc_front x.aux x.a.left) (by norm_num)
  have hb := (h.UA d).put_cols (x.small.loc_low x.aux x.a.left) (by norm_num)
  exact (((ha.add hb).promote (by decide : 0 < 100000)).add (h.impulse d)).widen
    (by norm_num)

end
end Theory.KitaevCut.Inset.Machine.Iron.Arch.Ready
