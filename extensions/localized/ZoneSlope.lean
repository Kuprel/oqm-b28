import Kitaev.Cut.Step

/-! Localizing the charge for a decision according to the side of the change in slope. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Zone
noncomputable section
open Finset

def ramp (A D z : ℝ) : ℝ := max 0 (min 1 ((z-A)/D))
def inner (A D z : ℝ) : ℝ := 1 - ramp A D z / 2
def outer (A D z : ℝ) : ℝ := (1 - ramp A D (-z)) / 2

theorem rrange (A D z : ℝ) : 0 ≤ ramp A D z ∧ ramp A D z ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem irange (A D z : ℝ) : 1/2 ≤ inner A D z ∧ inner A D z ≤ 1 := by
  unfold inner
  constructor <;> linarith [rrange A D z]

theorem orange (A D z : ℝ) : 0 ≤ outer A D z ∧ outer A D z ≤ 1/2 := by
  unfold outer
  constructor <;> linarith [rrange A D (-z)]

theorem rmono {z y D : ℝ} (A : ℝ) (hD : 0 < D) (h : z ≤ y) : ramp A D z ≤ ramp A D y :=
  max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) hD.le))

theorem rzero {z A D : ℝ} (hD : 0 < D) (h : z ≤ A) : ramp A D z = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le))

theorem rlip {D : ℝ} (_hD : 0 < D) (A x y : ℝ) :
    (ramp A D x - ramp A D y)^2 ≤ (x-y)^2/D^2 := by
  have h : ∀ a b : ℝ, (max 0 (min 1 a) - max 0 (min 1 b))^2 ≤ (a-b)^2 := by
    intro a b
    apply sq_le_sq.2
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    simpa using abs_min_sub_min_le_max (1:ℝ) a 1 b
  unfold ramp
  convert h ((x-A)/D) ((y-A)/D) using 1
  rw [← sub_div, sub_sub_sub_cancel_right, div_pow]

/-- A flip that crosses the corner pays the global Lipschitz constants.
Away from it one of the two costs can be reduced. -/
theorem cost {A D o i p j : ℝ} (hD : 0 < D)
    (hd : o = p ∨ i = j) (h : |(o+i)/2 - (p+j)/2| ≤ A) :
    (Tail.crd o i - Tail.crd p j)^2 ≤
      inner A D ((o+i)/2) * inner A D ((p+j)/2) * (i-j)^2 +
      outer A D ((o+i)/2) * outer A D ((p+j)/2) * (o-p)^2 := by
  have d := Tail.crd_change hd
  have u := abs_le.mp h
  rcases hd with rfl | rfl
  · rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    by_cases q : 0 ≤ (o+i)/2 ∧ 0 ≤ (o+j)/2
    · rw [Tail.crd, Tail.crd, max_eq_left q.1, max_eq_left q.2]
      have l := mul_le_mul (irange A D ((o+i)/2)).1 (irange A D ((o+j)/2)).1
        (by norm_num) (by linarith [(irange A D ((o+i)/2)).1])
      convert mul_le_mul_of_nonneg_right l (sq_nonneg (i-j)) using 1
      ring
    · have a : (o+i)/2 ≤ A ∧ (o+j)/2 ≤ A := by
        push Not at q
        by_cases w : 0 ≤ (o+i)/2
        · constructor <;> linarith [q w]
        · constructor <;> linarith
      rw [inner, inner, rzero hD a.1, rzero hD a.2]
      linarith
  · rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
    by_cases q : (o+i)/2 ≤ 0 ∧ (p+i)/2 ≤ 0
    · rw [Tail.crd, Tail.crd, max_eq_right q.1, max_eq_right q.2, sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (mul_nonneg (orange _ _ _).1 (orange _ _ _).1) (sq_nonneg _)
    · have a : -((o+i)/2) ≤ A ∧ -((p+i)/2) ≤ A := by
        push Not at q
        by_cases w : (o+i)/2 ≤ 0
        · constructor <;> linarith [q w]
        · constructor <;> linarith
      rw [outer, outer, rzero hD a.1, rzero hD a.2]
      linarith

/-- Lipschitz bound for the complementary coordinate on a circle of squared radius 2b. -/
theorem compl {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (ha' : a^2 ≤ b) (hc' : c^2 ≤ b) :
    (Real.sqrt (2*b-a^2) - Real.sqrt (2*b-c^2))^2 ≤ (a-c)^2 := by
  let x := Real.sqrt (2*b-a^2)
  let y := Real.sqrt (2*b-c^2)
  have hx : x^2 = 2*b-a^2 := Real.sq_sqrt (by nlinarith)
  have hy : y^2 = 2*b-c^2 := Real.sq_sqrt (by nlinarith)
  have hx' : 0 ≤ x := Real.sqrt_nonneg _
  have hy' : 0 ≤ y := Real.sqrt_nonneg _
  have hax : a ≤ x := by nlinarith
  have hcy : c ≤ y := by nlinarith
  change (x-y)^2 ≤ (a-c)^2
  rcases le_or_gt (x+y) 0 with h | h
  · rw [show x-y = 0 by linarith, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos h)
  rw [← mul_pow, show (x-y)*(x+y) = (c-a)*(c+a) by nlinarith, mul_pow, show (c-a)^2 = (a-c)^2 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) (sq_nonneg _)

end
end Theory.KitaevCut.Zone
