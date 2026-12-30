import RenewalCharge

/-!
# Trial series with a prescribed first block

The equation for a first block determines the full series length by length.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal
noncomputable section

variable {f g h : Series}

/-- Only suffixes of the word are used in the right factor. -/
theorem mul_local (f : Series) (w : Word)
    (agree : ∀ v : Word, v.length ≤ w.length → g v = h v) :
    (f ⋆ᵣ g) w = (f ⋆ᵣ h) w := by
  induction w generalizing f with
  | nil => rw [mul_nil, mul_nil, agree [] le_rfl]
  | cons i w ih =>
    rw [mul, mul, agree _ le_rfl, ih _ (fun v hv => agree v (by simp; omega))]

/-- For a block without a constant term only strictly shorter suffixes occur. -/
theorem mul_short (hz : f [] = 0) (w : Word)
    (agree : ∀ v : Word, v.length < w.length → g v = h v) :
    (f ⋆ᵣ g) w = (f ⋆ᵣ h) w := by
  cases w with
  | nil => simp [hz]
  | cons i w =>
    simp [mul, hz]
    exact mul_local _ w fun v hv => agree v (by simp; omega)

def approx (f : Series) : ℕ → Series
  | 0 => 0
  | k + 1 => empty + f ⋆ᵣ approx f k

def renewal (f : Series) : Series := fun w => approx f (w.length + 1) w

theorem approx_eq (hz : f [] = 0) (a b : ℕ) (w : Word)
    (ha : w.length < a) (hb : w.length < b) : approx f a w = approx f b w := by
  induction a generalizing b w with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [approx, Pi.add_apply]
      exact congrArg (empty w + ·) (mul_short hz w fun v hv => ih b v (by omega) (by omega))

theorem renewal_eq (hz : f [] = 0) : renewal f = empty + f ⋆ᵣ renewal f := by
  funext w
  change approx f (w.length + 1) w = _
  rw [approx, Pi.add_apply, Pi.add_apply]
  exact congrArg (empty w + ·) (mul_short hz w fun v hv =>
    approx_eq hz _ _ v hv (Nat.lt_succ_self _))

theorem unique (b : Series) (hz : f [] = 0)
    (hg : g = b + f ⋆ᵣ g) (hh : h = b + f ⋆ᵣ h) : g = h := by
  have aux (n : ℕ) (w : Word) (hn : w.length < n) : g w = h w := by
    induction n generalizing w with
    | zero => omega
    | succ n ih =>
      nth_rw 1 [hg, hh]
      simp only [Pi.add_apply]
      exact congrArg (b w + ·) (mul_short hz w fun v hv => ih v (by omega))
  exact funext fun w => aux _ w (Nat.lt_succ_self _)

variable (e : ℝ) (W : Series)

def block : Series := x + y ⋆ᵣ W ⋆ᵣ y
def trial : Series := renewal (block W)

@[simp] theorem block_nil : block W [] = 0 := by simp [block]
theorem expand : trial W = empty + block W ⋆ᵣ trial W := renewal_eq (block_nil W)
@[simp] theorem trial_nil : trial W [] = 1 := by
  have h := congrFun (expand W) []
  simpa using h

@[simp] theorem block0 : tailAt false (block W) = empty := by simp [block, x, y]
@[simp] theorem block1 : tailAt true (block W) = W ⋆ᵣ y := by simp [block, x, y]
@[simp] theorem trial0 : tailAt false (trial W) = trial W := by
  simpa [tailAt_mul] using congrArg (tailAt false) (expand W)
@[simp] theorem trial1 : tailAt true (trial W) = W ⋆ᵣ y ⋆ᵣ trial W := by
  simpa [tailAt_mul, assoc] using congrArg (tailAt true) (expand W)

theorem toggle_trial : toggle (trial W) = (y + x ⋆ᵣ W ⋆ᵣ y) ⋆ᵣ trial W := by
  apply ext <;> simp [tailAt_mul, x, y, assoc]

@[simp] theorem grade_x : grade x = x := by apply ext <;> simp [x]
@[simp] theorem grade_y : grade y = -y := by apply ext <;> simp [y]
@[simp] theorem end_x : endOne x = 0 := by apply ext <;> simp [x]
@[simp] theorem end_y : endOne y = y := by apply ext <;> simp [y]
@[simp] theorem toggle_y : toggle y = x := by apply ext <;> simp [x,y]
@[simp] theorem toggle_empty : toggle empty = 0 := by apply ext <;> simp
@[simp] theorem charge_x : charge e x = e • y := by
  apply ext <;> simp [x, y, tailAt_charge0, tailAt_charge1]
@[simp] theorem charge_y : charge e y = e • x := by
  apply ext <;> simp [x, y, tailAt_charge0, tailAt_charge1]

theorem end_mul_y (f : Series) : endOne (f ⋆ᵣ y) = f ⋆ᵣ y := by
  funext w
  induction w generalizing f with
  | nil => simp
  | cons i w ih =>
    change tailAt i (endOne (f ⋆ᵣ y)) w = tailAt i (f ⋆ᵣ y) w
    cases i
    · simp [tailAt_mul, show tailAt false y = 0 from rfl, ih]
    · have ey : tailAt true y = empty := by simp [y]
      have aux (b : ℝ) : endOne (b • empty) = 0 := by
        funext w; cases w <;> simp [endOne, empty]
      simp [tailAt_mul, ey, endOne_add, aux, ih, add_comm]

theorem end_block : endOne (block W) = y ⋆ᵣ W ⋆ᵣ y := by
  rw [block, endOne_add, end_x, zero_add, ← assoc, end_mul_y]

theorem neg_mul (u v : Series) : (-u) ⋆ᵣ v = -(u ⋆ᵣ v) := by
  rw [← neg_one_smul ℝ u, smul_mul, neg_one_smul]
theorem mul_neg (u v : Series) : u ⋆ᵣ (-v) = -(u ⋆ᵣ v) := by
  rw [← neg_one_smul ℝ v, mul_smul, neg_one_smul]

theorem grade_block (hw : grade W = W) : grade (block W) = block W := by
  simp only [block, grade_add, grade_mul, grade_x, grade_y, hw, neg_mul, mul_neg, neg_neg]

end
end Theory.KitaevCut.Renewal
