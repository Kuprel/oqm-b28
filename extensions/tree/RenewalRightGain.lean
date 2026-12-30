import RenewalLeftGain

/-!
# Identifying the right output

In reversed coordinates a flag at a vertex records whether the original
word ended with a one. The empty input is zero, so this flag implements
the end projection on every input considered in the Newton step.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Tree
noncomputable section

def flag : Word → Bool
  | true :: _ => true
  | _ => false

def pick (u : Series) : Series := fun w => if flag w then u w else 0

variable {E : Type} [AddCommGroup E] [Module ℝ E] {f : Series}
variable (C : Column E f) (e : ℝ) (u : Series)

def rightUpdate (i : Bool) (v : E) (s a : ℝ) : E :=
  C.step true v + e • (a • C.q - s • C.b) - (2 * (if i then a else 0)) • C.b

def rightState : Word → E
  | [] => 0
  | false::w => C.step false (rightState w) - (2 * put true u w) • C.b
  | true::w => rightUpdate C e (flag w) (rightState w) (leftRun u w) (u w)

def rightOut : Series := fun w => C.read (rightState C e u w) []

theorem right_read (w : Word) :
    C.read (rightState C e u w) =
      e • (cross (run back f) (put true u) w - cross f (put true (leftRun u)) w) -
      (2:ℝ) • (cross f (put true (pick u)) w + cross f (put false (put true u)) w) := by
  induction w with
  | nil => simp [rightState, cross_root _ (put_nil _ _)]
  | cons i w ih =>
    cases i <;>
      simp only [rightState, rightUpdate, map_add, map_sub, map_smul, C.shift, C.start, C.zeros,
        ih, cross_step, lastAt_add, lastAt_sub, lastAt_smul, put.eq_2, pick,
        Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true] <;> module

theorem right_value :
    rightOut C e u =
      e • (run back f ⋆ᵣ put true u - f ⋆ᵣ put true (leftRun u)) -
      (2:ℝ) • (f ⋆ᵣ put true (pick u) + f ⋆ᵣ put false (put true u)) := by
  funext w
  simp only [rightOut, right_read, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    cross_emit]

theorem reflect_sub (f g : Series) :
    reflected (f-g) = reflected f - reflected g := rfl
theorem reflect_add (f g : Series) :
    reflected (f+g) = reflected f + reflected g := rfl
theorem reflect_smul (c : ℝ) (f : Series) :
    reflected (c • f) = c • reflected f := rfl

theorem reflect_bit (i : Bool) :
    reflected (put i empty) = put i empty := by
  funext w
  cases w with
  | nil => rfl
  | cons j w =>
    cases w with
    | nil => rfl
    | cons k w =>
      have h : ∀ v : Word, 2 ≤ v.length → put i empty v = 0 := by
        rintro (_|⟨z,_|⟨x,v⟩⟩) h <;> simp_all [put,empty]
      rw [reflected, h _ (by simp), h _ (by simp)]

theorem reflect_proj (hu : u [] = 0) : reflected (proj u) = pick (reflected u) := by
  funext w
  cases w with
  | nil => simp [proj, reflected, hu, pick, flag]
  | cons i w => cases i <;> simp [proj, reflected, endOne, pick, flag, hu]

theorem right_output {f : Series} (C : Column E (reflected f)) (hu : u [] = 0) :
    rightOut C e (reflected u) = reflected (bil e u f) := by
  have h0 : reflected (run back u) = leftRun (reflected u) := by
    funext w
    change run back u w.reverse = _
    simpa only [reflected_twice] using Storage.reflected_run (reflected u) w
  have h1 : reflected (leftRun f) = run back (reflected f) := by
    funext w
    change leftRun f w.reverse = _
    simpa only [List.reverse_reverse] using (Storage.reflected_run f w.reverse).symm
  have hx : reflected x = x := reflect_bit _
  have hy : reflected y = y := reflect_bit _
  rw [right_value, bil, rightRun]
  simp only [reflect_sub, reflect_smul, reflected_mul, reflect_add, reflect_proj _ hu, hx, hy,
    h0, h1]
  simp only [assoc, mul_add, mul_smul]
  simp only [x_mul,y_mul]
  module

end
end Theory.KitaevCut.Renewal.Tree
