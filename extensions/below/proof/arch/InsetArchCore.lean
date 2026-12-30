import InsetArchTwice

/-!
# The symmetrized long cost before its diagonal terms
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8500
namespace Theory.KitaevCut.Inset.Machine.Iron.Arch.Ready
open Matrix Board Ends Ends.Line Ends.Line.Rim
noncomputable section
variable {x : Arch} (h : x.Ready)
include h

theorem body :
    Near x.big x.big x.body scale (twiceSum x.model.side.interior) (1/2^149 + 1/2^220) := by
  have hlo := x.small.loc_low x.aux x.a.left
  have hy := h.low.weight.both (x.small.loc_front x.aux x.a.left) hlo le_rfl
  have ht := h.aux.view.both hlo (x.small.loc_rear x.aux x.a.left) (by norm_num)
  have hv := h.TV.both hlo hlo (by norm_num)
  have he := (hy.add ht).sub hv
  rw [twice_add,twice_sub,add_sub_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
    Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_sub,← Matrix.mul_sub] at he
  simp only [SideData.interior,Matrix.mul_assoc]
  exact he.widen (b := 1/2^149 + 1/2^220) (by norm_num)

theorem bit (d e : Bool) (hd : x.a.left ∨ d) :
    Near x.big x.big (x.bit d e) scale (twiceSum (x.model.side.sideBit d e)) 0 := by
  have he := (h.low.weight.shade (s := x.a.s)).both
    (x.small.loc_edge x.aux x.a.left d hd) (x.small.loc_ap x.aux x.a.left e) le_rfl
  rw [zero_add] at he
  exact he

theorem patch :
    Near x.big x.big x.patch scale (twiceSum (x.model.side.localBits x.a.left)) 0 := by
  have he := h.bit true false (Or.inr rfl)
  have ht := h.bit true true (Or.inr rfl)
  unfold Arch.patch SideData.localBits
  by_cases hl : x.a.left = true
  · have hc := (h.bit false true (Or.inl hl)).add he
    erw [twice_add,zero_add] at hc
    rw [ite_eq_left hl,ite_eq_left hl]
    exact hc
  · rw [ite_eq_right hl,ite_eq_right hl]
    exact ht

theorem core :
    Near x.big x.big x.core scale (twiceSum (x.model.side.raw x.a.left)) (1/2^149 + 1/2^220) := by
  have hc := h.body.sub (h.patch.mult 2)
  erw [twice_scale,twice_sub,Int.cast_ofNat] at hc
  rw [show |(2:ℝ)| * 0 = 0 by norm_num,add_zero] at hc
  exact hc

theorem dot :
    Near x.big x.big (x.dotAt 0) scale (pull x.R.low x.model.side.vac) 0 :=
  h.E.place (x.small.loc_low x.aux x.a.left) (x.small.loc_low x.aux x.a.left) le_rfl

theorem ap (d : Bool) :
    Near x.big x.big (x.dotAt ((if d then 2 else 1)*x.n)) scale
      (pull (x.R.ap d) x.model.side.vac) 0 :=
  h.E.place (x.small.loc_ap x.aux x.a.left d) (x.small.loc_ap x.aux x.a.left d) le_rfl

theorem delta :
    Near x.big x.big x.delta scale (x.model.side.delta x.model.side.vac) 0 := by
  have hc := (h.dot.sub (h.ap false)).sub (h.ap true)
  rw [zero_add,zero_add] at hc
  exact hc

end
end Theory.KitaevCut.Inset.Machine.Iron.Arch.Ready
