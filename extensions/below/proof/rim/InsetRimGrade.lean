import InsetRimSpec

/-!
# Composition of signed rectangular operators
-/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace Theory.KitaevCut.Inset.Ends.Line.Rim
open Matrix Machine.Iron.Coef
noncomputable section
variable {I J K : Type} {s : I → ℝ} {t : J → ℝ} {u : K → ℝ} {d e : Bool}

def Graded (s : I → ℝ) (t : J → ℝ) (d : Bool) (X : Matrix I J ℝ) :=
  ∀ i j, s i * X i j = polarity d * t j * X i j

namespace Graded
variable {A B : Matrix I J ℝ} {C : Matrix J K ℝ}

theorem zero : Graded s t d 0 := by intro i j; simp

theorem add (h : Graded s t d A) (g : Graded s t d B) : Graded s t d (A+B) := by
  intro i j
  rw [Matrix.add_apply,_root_.mul_add,h,g,_root_.mul_add]

theorem sub (h : Graded s t d A) (g : Graded s t d B) : Graded s t d (A-B) := by
  intro i j
  rw [Matrix.sub_apply,_root_.mul_sub,h,g,_root_.mul_sub]

theorem neg (h : Graded s t d A) : Graded s t d (-A) := by
  intro i j
  rw [Matrix.neg_apply,_root_.mul_neg,h,_root_.mul_neg]

theorem scale (h : Graded s t d A) (c : ℝ) : Graded s t d (c • A) := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,mul_left_comm,h,mul_left_comm]

theorem mark (h : Graded s t d A) (a : Basis I) :
    Graded s t d (marked a A) := by
  intro i j
  rw [marked,of_apply,mul_left_comm,h,mul_left_comm]

theorem mm [Fintype J] (h : Graded s t d A) (g : Graded t u e C) :
    Graded s u (d ^^ e) (A*C) := by
  intro i k
  simp only [Matrix.mul_apply,Finset.mul_sum,polarity_flip]
  apply Finset.sum_congr rfl
  intro j _
  rw [← _root_.mul_assoc,h]
  linear_combination polarity d * A i j * g j k

theorem swap (h : Graded s t d A) : Graded t s d Aᵀ := by
  intro j i
  rw [transpose_apply,_root_.mul_assoc (polarity d),h]
  simp only [← _root_.mul_assoc,polarity_sq,one_mul]

end Graded

def neutral (_ : Unit) : ℝ := 1
variable [Fintype I]

structure Grading (a : Basis I) : Prop where
  tag : ∀ i, a.tag i ≠ 0
  start : Graded a.tag neutral false a.initial
  step : ∀ d, Graded a.tag a.tag d (a.trans d)

theorem grading {a : Basis I} (h : a.Valid) (ha : ∀ i, a.tag i ≠ 0) : Grading a := by
  refine ⟨ha,?_,?_⟩
  · rintro i ⟨⟩
    simpa only [neutral,polarity,Bool.false_eq_true,↓reduceIte,one_mul] using h.first i
  · intro d i j
    rw [show polarity d = sign [d] by cases d <;> rfl]
    exact h.next d i j

theorem Grading.pure {a : Basis I} (h : Grading a) (l : Bool) (i : I) :
    Pure (a.tag i) (a.col l i) := by
  have hp (w : Word) (j : I) : a.tag j * a.run w j () = sign w * a.run w j () := by
    induction w generalizing j with
    | nil => simpa [Basis.run,neutral,polarity,sign] using h.start j ()
    | cons d w ih =>
      have he : sign (d :: w) = sign [d] * sign w := sign_append [d] w
      simp only [Basis.run,Matrix.mul_apply,Finset.mul_sum,he]
      apply Finset.sum_congr rfl
      intro k _
      rw [← _root_.mul_assoc,h.step,show polarity d = sign [d] by cases d <;> rfl]
      linear_combination sign [d] * a.trans d j k * ih k
  funext w
  have he : sign (Basis.order l w) = sign w := by cases l <;> simp [Basis.order,sign_reverse]
  simp only [grade,Basis.col,Pi.smul_apply,smul_eq_mul,hp,he]

end
end Theory.KitaevCut.Inset.Ends.Line.Rim
