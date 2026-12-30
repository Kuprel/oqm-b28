import RenewalWords

/-!
# The charge on word series

The sign in a flip is the parity of the bits preceding that flip.
The virtual bit preceding the first letter is zero for `charge` and one
for `plus`. The product rule includes the contribution across a split.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal
noncomputable section

def sign : Word → ℝ
  | [] => 1
  | false :: w => sign w
  | true :: w => -sign w

def grade (f : Series) : Series := fun w => sign w * f w

def toggle (f : Series) : Series
  | [] => 0
  | i :: w => f ((!i) :: w)

def endOne (f : Series) : Series := fun w => if w.getLast? = some true then f w else 0

def charge (e : ℝ) (f : Series) : Series
  | [] => 0
  | false :: w => e * f (true :: w) + charge e (tailAt false f) w
  | true :: w => e * f (false :: w) - charge e (tailAt true f) w - 2 * toggle (tailAt true f) w

def plus (e : ℝ) (f : Series) : Series := charge e f + (2 : ℝ) • toggle f

variable (e a : ℝ) (f g : Series)

@[simp] theorem grade_nil : grade f [] = f [] := by simp [grade, sign]
@[simp] theorem toggle_nil : toggle f [] = 0 := rfl
@[simp] theorem endOne_nil : endOne f [] = 0 := rfl
@[simp] theorem charge_nil : charge e f [] = 0 := rfl
@[simp] theorem tailAt_grade0 : tailAt false (grade f) = grade (tailAt false f) := rfl
@[simp] theorem tailAt_grade1 : tailAt true (grade f) = -grade (tailAt true f) := by
  funext w
  simp [grade, tailAt, sign]
@[simp] theorem tailAt_toggle0 : tailAt false (toggle f) = tailAt true f := rfl
@[simp] theorem tailAt_toggle1 : tailAt true (toggle f) = tailAt false f := rfl
@[simp] theorem tailAt_end0 : tailAt false (endOne f) = endOne (tailAt false f) := by
  funext w
  cases w <;> rfl
@[simp] theorem tailAt_end1 : tailAt true (endOne f) =
    endOne (tailAt true f) + tailAt true f [] • empty := by
  funext w
  cases w with
  | nil => simp [endOne, tailAt]
  | cons i w => simp [endOne, tailAt, empty, List.getLast?_cons_of_ne_nil]
theorem tailAt_charge0 : tailAt false (charge e f) =
    e • tailAt true f + charge e (tailAt false f) := rfl
theorem tailAt_charge1 : tailAt true (charge e f) =
    e • tailAt false f - charge e (tailAt true f) - (2 : ℝ) • toggle (tailAt true f) := rfl

@[simp] theorem grade_zero : grade 0 = 0 := by funext w; simp [grade]
@[simp] theorem grade_empty : grade empty = empty := by
  funext w; cases w <;> simp [grade, empty, sign]
theorem grade_add : grade (f + g) = grade f + grade g := by
  funext w; simp [grade, _root_.mul_add]
theorem grade_smul : grade (a • f) = a • grade f := by
  funext w; simp [grade]; ring
@[simp] theorem endOne_zero : endOne 0 = 0 := by funext w; simp [endOne]
@[simp] theorem endOne_empty : endOne empty = 0 := by
  funext w; cases w <;> simp [endOne, empty]
theorem endOne_add : endOne (f + g) = endOne f + endOne g := by
  funext w; simp [endOne]; split <;> simp
theorem endOne_neg : endOne (-f) = -endOne f := by
  funext w; simp [endOne]; split <;> simp
@[simp] theorem toggle_zero : toggle 0 = 0 := by apply ext <;> simp
theorem toggle_add : toggle (f + g) = toggle f + toggle g := by apply ext <;> simp
theorem toggle_smul : toggle (a • f) = a • toggle f := by apply ext <;> simp
theorem toggle_mul : toggle (f ⋆ᵣ g) = toggle f ⋆ᵣ g + f [] • toggle g := by
  apply ext <;> simp [tailAt_mul, add_comm]
theorem grade_mul : grade (f ⋆ᵣ g) = grade f ⋆ᵣ grade g := by
  funext w
  induction w generalizing f with
  | nil => simp
  | cons i w ih =>
    change tailAt i (grade (f ⋆ᵣ g)) w = tailAt i (grade f ⋆ᵣ grade g) w
    cases i <;> simp only [tailAt_grade0, tailAt_grade1, tailAt_mul, grade_add,
      grade_smul, grade_nil, show ∀ (u v : Series), (-u) ⋆ᵣ v = -(u ⋆ᵣ v) from
        fun u v => by rw [← neg_one_smul ℝ u, smul_mul, neg_one_smul],
      Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, ih]; ring

@[simp] theorem charge_zero : charge e 0 = 0 := by
  funext w
  induction w with
  | nil => rfl
  | cons i w ih => cases i <;> simp [charge, ih]
@[simp] theorem charge_empty : charge e empty = 0 := by
  apply ext <;> simp [tailAt_charge0, tailAt_charge1]
theorem charge_add : charge e (f + g) = charge e f + charge e g := by
  funext w
  induction w generalizing f g with
  | nil => simp
  | cons i w ih =>
    cases i <;> simp only [charge, Pi.add_apply, tailAt_add, toggle_add, ih] <;> ring
theorem charge_smul : charge e (a • f) = a • charge e f := by
  funext w
  induction w generalizing f with
  | nil => simp
  | cons i w ih =>
    cases i <;> simp only [charge, Pi.smul_apply, smul_eq_mul, tailAt_smul, toggle_smul, ih] <;> ring

/-- Discrete product rule, including a term for the first bit of the right factor. -/
theorem charge_mul : charge e (f ⋆ᵣ g) =
    charge e f ⋆ᵣ g + grade f ⋆ᵣ charge e g + (2 : ℝ) • (endOne (grade f) ⋆ᵣ toggle g) := by
  funext w
  induction w generalizing f with
  | nil => simp
  | cons i w ih =>
    change tailAt i (charge e (f ⋆ᵣ g)) w = tailAt i _ w
    cases i <;> simp only [tailAt_charge0, tailAt_charge1, tailAt_mul, charge_add,
      charge_smul, tailAt_smul, tailAt_add, charge_nil, zero_smul, zero_add, grade_nil,
      tailAt_grade0, tailAt_grade1, tailAt_end0, tailAt_end1, endOne_nil, endOne_neg,
      toggle_add, toggle_smul, toggle_mul, add_mul, sub_mul, smul_mul, empty_mul,
      show ∀ (u v : Series), (-u) ⋆ᵣ v = -(u ⋆ᵣ v) from fun u v => by
        rw [← neg_one_smul ℝ u, smul_mul, neg_one_smul],
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, ih] <;> ring

end
end Theory.KitaevCut.Renewal
