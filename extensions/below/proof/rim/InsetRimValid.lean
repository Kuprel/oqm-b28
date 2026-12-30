import InsetRimFill
import InsetRimRead

/-!
# Consistency and the parity constraint of the long systems
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Theory.KitaevCut.Inset.Ends.Line.Rim
open Matrix Machine.Iron.Coef
noncomputable section
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    {z : Spec I K}

theorem Clean.extension (h : Clean z) (d : Bool) :
    Graded z.a.tag z.tag (!d) (z.extension d) := by
  have hu := ((h.main.step d).mm z.front_grade).cast (Bool.xor_true _)
  have hv := ((h.U.mm (h.main.step d)).mm z.low_grade).cast
    (show (true ^^ d ^^ false) = !d by cases d <;> decide)
  exact (hu.add hv).add (h.impulse d)

theorem Clean.shift (h : Clean z) (d : Bool) : Graded z.tag z.tag d (z.shift d) := by
  simp only [Spec.shift]
  apply fill_grade
  · exact ((h.main.step d).mm z.low_grade).cast (Bool.xor_false _)
  · cases d; exact z.low_grade; exact Graded.zero
  · cases d; exact Graded.zero; exact z.low_grade
  · exact h.extension d
  · cases d
    · exact Graded.zero
    · exact h.mask.cast (Bool.xor_true _).symm
  · intro hl
    cases d
    · exact h.mask.cast (by rw [hl]; rfl)
    · exact Graded.zero
  · exact (((h.extra.step d).mm z.rear_grade).cast (Bool.xor_comm _ _)).add
      (((h.V.mm (h.main.step d)).mm z.low_grade).cast (Bool.xor_false _))

omit [Fintype K] [DecidableEq I] [DecidableEq K] in
theorem Clean.nonzero (h : Clean z) (j : High z.l I K) : z.tag j ≠ 0 := by
  have hp (d : Bool) : polarity d ≠ 0 := by cases d <;> norm_num [polarity]
  rcases j with i|k
  · exact mul_ne_zero (hp _) (h.main.tag i.2)
  · exact mul_ne_zero (hp _) (h.extra.tag k)

theorem Clean.large (h : Clean z) : z.system.Valid := by
  constructor
  · change z.a.read * z.side.route.low * z.system.initial = 1
    rw [Matrix.mul_assoc,z.launch_low,h.valid.start]
  · intro d
    change z.a.read * z.side.route.low * z.system.trans d = 0
    rw [Matrix.mul_assoc,z.shift_low,← Matrix.mul_assoc,h.valid.step,Matrix.zero_mul]
  · intro i
    have hz := h.launch i ()
    rw [show polarity false = 1 by rfl,show neutral () = 1 by rfl,one_mul,one_mul] at hz
    exact hz
  · intro d i j
    rw [show sign [d] = polarity d by cases d <;> rfl]
    exact h.shift d i j

theorem Clean.good (h : Clean z) : z.side.Good z.l z.e :=
  ⟨h.valid,h.large,z.start,z.step⟩

theorem Clean.raw (h : Clean z) (hl : z.l = false) :
    Graded z.tag z.tag true (z.side.raw false) := by
  have ht := h.cost.cast hl
  have ha := z.rear_grade.cast hl
  have hb := h.V.cast hl
  have hc := (z.edge_grade true).cast (show (true && z.l) = false by rw [hl];rfl)
  have hs := ha.sub (hb.mm z.low_grade)
  have he := ((z.front_grade.swap.mm ht).mm z.low_grade).add
    ((z.low_grade.swap.mm h.view).mm hs)
  have ho := (hc.swap.mm (ht.mark z.a)).mm (z.ap_grade true)
  exact he.sub (ho.scale 2)

theorem Clean.odd (h : Clean z) (hl : z.l = false) :
    OffBlock z.side.full.tag (z.side.main false) := by
  have hr := h.raw hl
  have hm : Graded z.tag z.tag true (z.side.main false) := (hr.add hr.swap).scale _
  intro i j hij
  change z.tag i = z.tag j at hij
  have hd := hm i j
  rw [hij,show polarity true = -1 by rfl] at hd
  exact (mul_eq_zero.mp (show z.tag j * z.side.main false i j = 0 by
    linarith only [hd])).resolve_left (h.nonzero _)

end
end Theory.KitaevCut.Inset.Ends.Line.Rim
