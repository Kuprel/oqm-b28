import PowerWordsRange

/-! Single-coordinate changes and prefix parities on a cut. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WordLength
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open AnchorPower

open PowerWords PartialBasis
variable {a₁ a₂ : ℝ} {p₁ p₂ : Cube n}

noncomputable def toggle : ∀ n, ℕ → Cube n → Cube n
  | 0, _, x => x
  | _+1, 0, x => Sum.elim Sum.inr Sum.inl x
  | n+1, i+1, x =>
      Sum.elim (fun y => Sum.inl (toggle n i y)) (fun y => Sum.inr (toggle n i y)) x

noncomputable def spin : ∀ n, ℕ → Cube n → ℝ
  | 0, _, _ => 1
  | _+1, 0, x => Sum.elim (fun _ => 1) (fun _ => -1) x
  | n+1, i+1, x => Sum.elim (spin n i) (spin n i) x

noncomputable def parity : ∀ n, ℕ → Cube n → ℝ
  | 0, _, _ => 1
  | _+1, 0, _ => 1
  | n+1, i+1, x => Sum.elim (parity n i) (fun y => -parity n i y) x

theorem twice (i : ℕ) (x : Cube n) : toggle n i (toggle n i x) = x := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => cases x <;> rfl
    | succ i =>
      cases x with
      | inl y => exact congrArg Sum.inl (ih i y)
      | inr y => exact congrArg Sum.inr (ih i y)

theorem exchange (i j : ℕ) (x : Cube n) :
    toggle n i (toggle n j x) = toggle n j (toggle n i x) := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => cases j <;> cases x <;> rfl
    | succ i =>
      cases j with
      | zero => cases x <;> rfl
      | succ j =>
        cases x with
        | inl y => exact congrArg Sum.inl (ih i j y)
        | inr y => exact congrArg Sum.inr (ih i j y)

theorem spin_pm (i : ℕ) (x : Cube n) : spin n i x = 1 ∨ spin n i x = -1 := by
  induction n generalizing i with
  | zero => exact .inl rfl
  | succ n ih =>
    cases i with
    | zero =>
      rcases x with x|x
      · exact .inl rfl
      · exact .inr rfl
    | succ i => rcases x with x|x <;> exact ih i x

theorem parity_pm (i : ℕ) (x : Cube n) : parity n i x = 1 ∨ parity n i x = -1 := by
  induction n generalizing i with
  | zero => exact .inl rfl
  | succ n ih =>
    cases i with
    | zero => exact .inl rfl
    | succ i =>
      rcases x with x|x
      · exact ih i x
      · change -parity n i x = 1 ∨ -parity n i x = -1
        rcases ih i x with e|e <;> simp [e]

theorem same_bit (h : i ≠ j) (x : Cube n) : spin n i (toggle n j x) = spin n i x := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => cases j with
      | zero => contradiction
      | succ j => cases x <;> rfl
    | succ i =>
      cases j with
      | zero => cases x <;> rfl
      | succ j => rcases x with x|x <;> exact ih (by omega : i ≠ j) x

theorem parity_vac (n i : ℕ) : parity n i (vac n) = 1 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => cases i with
    | zero => rfl
    | succ i => exact ih i

theorem parity_toggle (hi : i ≤ n) (j : ℕ) (x : Cube n) :
    parity n i (toggle n j x) = if j < i then -parity n i x else parity n i x := by
  induction n generalizing i j with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [parity]
  | succ n ih =>
    cases i with
    | zero => simp [parity]
    | succ i =>
      cases j with
      | zero =>
        rw [ite_eq_left (Nat.zero_lt_succ i)]
        rcases x with y|y
        · rfl
        · exact (neg_neg (parity n i y)).symm
      | succ j =>
        simp only [Nat.succ_lt_succ_iff]
        rcases x with y|y
        · exact ih (Nat.le_of_succ_le_succ hi) j y
        · change -parity n i (toggle n j y) = _
          rw [ih (Nat.le_of_succ_le_succ hi)]
          split <;> rfl

def two (n j : ℕ) (x : Cube n) := toggle n j (toggle n (j+1) x)

theorem crossing (hi : i ≤ n) (hj : j+1 ≠ i) (x : Cube n) :
    parity n i (two n j x) = parity n i x := by
  rw [two,parity_toggle hi,parity_toggle hi]
  by_cases h : j < i
  · have h' : j+1 < i := by omega
    simp [h,h']
  · have h' : ¬ j+1 < i := by omega
    simp [h,h']

end
end Theory.KitaevCut.WordLength
