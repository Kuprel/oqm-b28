import RenewalColumn

/-!
# Identifying the left output

The two delayed inputs distinguish the previous bit. The one-bit
delay on a one accounts for the projection of the left factor.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Tree
noncomputable section

variable {E : Type} [AddCommGroup E] [Module ℝ E] {f : Series}
variable (C : Column E f) (e : ℝ) (u : Series)

def leftUpdate (v : E) (h j s a : ℝ) : E :=
  C.step true v + e • (s • C.b - a • C.q) -
    (2*h) • C.step true C.b - (2*j) • C.b

def leftState : Word → E
  | [] => 0
  | false::w => C.step false (leftState w)
  | true::w => leftUpdate C e (leftState w) (put true u w) (put false u w)
      (leftRun u w) (u w)

def leftOut : Series := fun w =>
  C.read (leftState C e u w) [] - 2 * f [] * put true u w

theorem left_read (w : Word) :
    C.read (leftState C e u w) =
      e • (cross f (put true (leftRun u)) w - cross (run back f) (put true u) w) -
      (2:ℝ) • (cross (lastAt true f) (put true (put true u)) w +
        cross f (put true (put false u)) w) := by
  induction w with
  | nil => simp [leftState, cross_root _ (put_nil _ _)]
  | cons i w ih =>
    cases i <;>
      simp only [leftState, leftUpdate, map_add, map_sub, map_smul, C.shift, C.start, C.zeros,
        ih, cross_step, lastAt_add, lastAt_sub, lastAt_smul, put.eq_2,
        Bool.false_eq_true, ite_false, ite_true] <;> module

theorem left_output : leftOut C e u = bil e f u := by
  have h :
      leftOut C e u =
      e • (f ⋆ᵣ put true (leftRun u) - run back f ⋆ᵣ put true u) -
      (2:ℝ) • (lastAt true f ⋆ᵣ put true (put true u) + f ⋆ᵣ put true (put false u)) -
      (2*f []) • put true u := by
    funext w
    simp only [leftOut, left_read, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      cross_emit]
  rw [h, bil, rightRun, proj_last]
  simp only [add_mul, smul_mul, empty_mul, assoc, y_mul, x_mul]
  module

end
end Theory.KitaevCut.Renewal.Tree
