import InsetRimMatch

/-!
# Checking the sign on each strip
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Inset.Ends.Line.Rim
open Matrix Machine.Iron.Coef
noncomputable section
variable {I K W : Type} {s : I → ℝ} {t : W → ℝ} {d e : Bool} {A : Matrix I W ℝ}

theorem Graded.cast (h : Graded s t d A) (he : d = e) : Graded s t e A := he ▸ h

theorem Graded.adjust (h : Graded s t (e ^^ d) A) (i : I) (j : W) :
    polarity e * s i * A i j = polarity d * t j * A i j := by
  rw [_root_.mul_assoc,h,polarity_flip]
  simp only [← _root_.mul_assoc,polarity_sq,one_mul]

variable {z : Spec I K}

theorem fill_grade {A B C D E F : Matrix I W ℝ} {G : Matrix K W ℝ}
    (ha : Graded z.a.tag t d A) (hb : Graded z.a.tag t d B)
    (hc : Graded z.a.tag t (!d) C) (hd : Graded z.a.tag t (!d) D)
    (he : Graded z.a.tag t (z.l ^^ d) E) (hf : z.l → Graded z.a.tag t d F)
    (hg : Graded z.b.tag t (z.l ^^ d) G) :
    Graded z.tag t d (fill z.l A B C D E F G) := by
  rintro (⟨k,i⟩|j) w
  · have hu : k.val < 6 := k.isLt.trans_le (by unfold layers; split <;> decide)
    rw [Spec.tag_slot]
    change polarity (layerOdd z.l k.val) * z.a.tag i * slot k.val A B C D E F i w =
      _ * _ * slot k.val A B C D E F i w
    have hk : k.val = 5 → z.l := by
      intro h
      have h' := k.isLt
      rw [h,layers] at h'
      split at h'
      · assumption
      · omega
    interval_cases k.val
    · exact (ha.cast (Bool.false_xor d).symm).adjust i w
    · exact (hb.cast (Bool.false_xor d).symm).adjust i w
    · exact (hc.cast (Bool.true_xor d).symm).adjust i w
    · exact (hd.cast (Bool.true_xor d).symm).adjust i w
    · exact he.adjust i w
    · exact ((hf (hk (by rfl))).cast (Bool.false_xor d).symm).adjust i w
  · exact hg.adjust j w

variable [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

omit [DecidableEq I] [DecidableEq K] in
theorem Clean.launch (h : Clean z) : Graded z.tag neutral false z.launch :=
  fill_grade h.main.start Graded.zero Graded.zero (h.U.mm h.main.start) Graded.zero
    (fun _ => Graded.zero) (h.V.mm h.main.start)

theorem Clean.impulse (h : Clean z) (d : Bool) :
    Graded z.a.tag z.tag (!d) (z.impulse d) := by
  have ha := ((h.main.step (!d)).mm z.low_grade).cast (Bool.xor_false _)
  have hb := (((h.main.step (!d)).mm (h.main.step false)).mm (z.ap_grade false)).cast
    (show ((!d) ^^ false ^^ false) = !d by cases d <;> rfl)
  simp only [Spec.impulse]
  split
  · exact (((ha.scale _).sub (hb.scale _)).mark _).scale _
  · cases d
    · exact ((ha.scale _).sub Graded.zero).mark _ |>.neg
    · have hx := ((h.main.step true).mm (h.main.step true)).mm (z.ap_grade false)
      have hy := ((h.main.step true).mm (h.main.step false)).mm (z.ap_grade true)
      exact ((ha.scale _).sub ((hx.add hy).scale _)).mark _ |>.neg

theorem Clean.mask (h : Clean z) : Graded z.a.tag z.tag (!z.l) z.mask := by
  simp only [Spec.mask]
  split
  · next hl =>
    exact ((h.main.step false).mm (z.ap_grade false)).cast (by rw [hl];rfl)
  · next hl =>
    exact (((h.main.step true).mm (z.ap_grade false)).add
      ((h.main.step false).mm (z.ap_grade true))).cast (by simp [hl])

end
end Theory.KitaevCut.Inset.Ends.Line.Rim
