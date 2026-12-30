import InsetTripleCharge
import InsetEndGrade

/-!
# Appending one bit to a charged column

These identities allow the charge to be evaluated using only the original
columns and their one-bit extensions. At the left end the initial virtual
bit is one. At the right end the column is read in the other direction.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section

def snoc (d : Bool) (f : Series) : Series := fun w => f (w ++ [d])

theorem charge_snoc (e : ℝ) (f : Series) (d : Bool) (w : Word) :
    charge e f (w ++ [d]) = charge e (snoc d f) w +
      e * grade (snoc (!d) f) w + 2 * endOne (grade (snoc (!d) f)) w := by
  induction w generalizing f with
  | nil => cases d <;> simp [snoc,charge,endOne,grade,sign]
  | cons a w ih =>
    have g (k : Bool) : tailAt k (snoc d f) = snoc d (tailAt k f) := rfl
    cases a
    · rw [List.cons_append,charge,ih,charge,g]
      simp only [tailAt,snoc,grade,sign,List.cons_append,endOne]
      cases w <;> simp [List.getLast?_cons_of_ne_nil]
      ring
    · rw [List.cons_append,charge,ih,charge,g]
      cases w with
      | nil => cases d <;> simp [toggle,tailAt,snoc,grade,sign,endOne] <;> ring
      | cons a w =>
        simp only [toggle,tailAt,snoc,grade,sign,List.cons_append,endOne]
        simp [List.getLast?_cons_of_ne_nil]
        split <;> ring

theorem plus_snoc (e : ℝ) (f : Series) (d : Bool) (w : Word) :
    plus e f (w ++ [d]) = plus e (snoc d f) w +
      e * grade (snoc (!d) f) w + 2 * highEnd (grade (snoc (!d) f)) w := by
  simp only [plus,Pi.add_apply,Pi.smul_apply,smul_eq_mul,charge_snoc,highEnd]
  cases w <;> simp [toggle,snoc,grade,sign,empty]
  ring

variable {s : ℝ} {f : Series}

theorem pure_snoc (h : Pure s f) (d : Bool) :
    Pure (s * sign [d]) (snoc d f) := by
  funext w
  change sign w * f (w ++ [d]) = s * sign [d] * f (w ++ [d])
  have hv := h.at_word (w ++ [d])
  rw [sign_append] at hv
  linear_combination sign [d] * hv - sign w * f (w ++ [d]) * (sign_square [d])

theorem pure_tail (h : Pure s f) (d : Bool) :
    Pure (s * sign [d]) (tailAt d f) := by
  funext w
  change sign w * f (d :: w) = s * sign [d] * f (d :: w)
  have hv := h.at_word (d :: w)
  cases d <;> simp only [sign] at hv ⊢ <;> linarith

theorem pure_toggle (h : Pure s f) : Pure (-s) (toggle f) := by
  funext w
  cases w with
  | nil => simp [grade]
  | cons d w =>
    have hv := h.at_word ((!d) :: w)
    cases d <;> simp only [toggle,grade,sign,Bool.not_false,Bool.not_true,Pi.smul_apply,smul_eq_mul] at hv ⊢ <;> linarith

theorem high_smul (c : ℝ) (v : Series) : highEnd (c • v) = c • highEnd v := by
  funext w
  simp only [highEnd,Pi.add_apply,Pi.smul_apply,smul_eq_mul,endOne]
  split <;> ring

theorem first_charge (e : ℝ) (h : Pure s f) (d : Bool) (w : Word) :
    plus e f (w ++ [d]) = plus e (snoc d f) w -
      s * sign [d] * (e * snoc (!d) f w + 2 * highEnd (snoc (!d) f) w) := by
  have hd : sign [!d] = -sign [d] := by cases d <;> simp [sign]
  rw [plus_snoc,show grade (snoc (!d) f) = _ from pure_snoc h _,high_smul,hd]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem last_charge (e : ℝ) (h : Pure s f) (d : Bool) (w : Word) :
    grade (charge e f) (d :: w) = grade (charge e (tailAt d f)) w -
      s * (e * tailAt (!d) f w + 2 * sign [d] * (if d then toggle (tailAt d f) w else 0)) := by
  have hx := (pure_tail h (!d)).at_word w
  have hy := (pure_toggle (pure_tail h d)).at_word w
  cases d <;> simp only [grade,charge,sign,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,↓reduceIte,tailAt] at hx hy ⊢
  · linear_combination e * hx
  · linear_combination -e * hx + 2 * hy

end
end Theory.KitaevCut.Inset.Ends.Line
