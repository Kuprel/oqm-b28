import TrialLine

/-!
# Real series on binary words

The coefficient at any word of a product only involves its finitely many
splits. No summability is needed for the word identities.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal
noncomputable section

abbrev Word := List Bool
abbrev Series := Word → ℝ

def tailAt (i : Bool) (f : Series) : Series := fun w => f (i :: w)

def empty : Series
  | [] => 1
  | _ :: _ => 0

def put (i : Bool) (f : Series) : Series
  | [] => 0
  | j :: w => if j = i then f w else 0

def x : Series := put false empty
def y : Series := put true empty

def mul (f g : Series) : Series
  | [] => f [] * g []
  | i :: w => f [] * g (i :: w) + mul (tailAt i f) g w

scoped infixr:72 " ⋆ᵣ " => Theory.KitaevCut.Renewal.mul

variable (f g h : Series) (a : ℝ) (i : Bool)

theorem ext (he : f [] = g []) (h0 : tailAt false f = tailAt false g)
    (h1 : tailAt true f = tailAt true g) : f = g := by
  funext w
  rcases w with _ | ⟨_ | _, w⟩
  · exact he
  · exact congrFun h0 w
  · exact congrFun h1 w

@[simp] theorem tailAt_add : tailAt i (f + g) = tailAt i f + tailAt i g := rfl
@[simp] theorem tailAt_sub : tailAt i (f - g) = tailAt i f - tailAt i g := rfl
@[simp] theorem tailAt_smul : tailAt i (a • f) = a • tailAt i f := rfl
@[simp] theorem tailAt_neg : tailAt i (-f) = -tailAt i f := rfl
@[simp] theorem tailAt_zero : tailAt i 0 = 0 := rfl
@[simp] theorem tailAt_empty : tailAt i empty = 0 := rfl
@[simp] theorem tailAt_put (j : Bool) :
    tailAt i (put j f) = if i = j then f else 0 := by
  funext w
  by_cases hij : i = j <;> simp [tailAt, put, hij]

@[simp] theorem empty_nil : empty [] = 1 := rfl
@[simp] theorem put_nil : put i f [] = 0 := rfl
@[simp] theorem x_nil : x [] = 0 := rfl
@[simp] theorem y_nil : y [] = 0 := rfl
@[simp] theorem mul_nil : (f ⋆ᵣ g) [] = f [] * g [] := rfl
theorem tailAt_mul : tailAt i (f ⋆ᵣ g) = f [] • tailAt i g + tailAt i f ⋆ᵣ g := rfl

@[simp] theorem zero_mul : (0 : Series) ⋆ᵣ f = 0 := by
  funext w
  induction w with
  | nil => simp
  | cons i w ih => simp [mul, ih]

@[simp] theorem mul_zero : f ⋆ᵣ (0 : Series) = 0 := by
  funext w
  induction w generalizing f with
  | nil => simp
  | cons i w ih => simp [mul, ih]

@[simp] theorem empty_mul : empty ⋆ᵣ f = f := by
  apply ext <;> simp [tailAt_mul]

theorem mul_empty : f ⋆ᵣ empty = f := by
  funext w
  induction w generalizing f with
  | nil => simp
  | cons i w ih => simp [mul, empty, ih, tailAt]

@[simp] theorem put_mul : put i f ⋆ᵣ g = put i (f ⋆ᵣ g) := by
  apply ext <;> cases i <;> simp [tailAt_mul]

theorem add_mul : (f + g) ⋆ᵣ h = f ⋆ᵣ h + g ⋆ᵣ h := by
  funext w
  induction w generalizing f g with
  | nil => simp [add_mul]
  | cons i w ih => simp only [mul, Pi.add_apply, tailAt_add, ih]; ring

theorem mul_add : f ⋆ᵣ (g + h) = f ⋆ᵣ g + f ⋆ᵣ h := by
  funext w
  induction w generalizing f with
  | nil => simp [mul_add]
  | cons i w ih => simp only [mul, Pi.add_apply, ih]; ring

theorem smul_mul : (a • f) ⋆ᵣ g = a • (f ⋆ᵣ g) := by
  funext w
  induction w generalizing f with
  | nil => simp [mul_assoc]
  | cons i w ih => simp only [mul, Pi.smul_apply, smul_eq_mul, tailAt_smul, ih]; ring

theorem mul_smul : f ⋆ᵣ (a • g) = a • (f ⋆ᵣ g) := by
  funext w
  induction w generalizing f with
  | nil => simp; ring
  | cons i w ih => simp only [mul, Pi.smul_apply, smul_eq_mul, ih]; ring

theorem sub_mul : (f - g) ⋆ᵣ h = f ⋆ᵣ h - g ⋆ᵣ h := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, add_mul, smul_mul, neg_one_smul, sub_eq_add_neg]

theorem mul_sub : f ⋆ᵣ (g - h) = f ⋆ᵣ g - f ⋆ᵣ h := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ h, mul_add, mul_smul, neg_one_smul, sub_eq_add_neg]

theorem assoc : (f ⋆ᵣ g) ⋆ᵣ h = f ⋆ᵣ g ⋆ᵣ h := by
  funext w
  induction w generalizing f with
  | nil => simp [mul_assoc]
  | cons i w ih =>
    simp only [mul, tailAt_mul, add_mul, smul_mul, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, ih]
    ring

theorem x_mul : x ⋆ᵣ f = put false f := by simp [x]
theorem y_mul : y ⋆ᵣ f = put true f := by simp [y]

end
end Theory.KitaevCut.Renewal
