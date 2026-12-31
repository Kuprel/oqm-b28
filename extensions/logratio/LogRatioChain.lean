import LogRatioEdges

/-!
# The diagonal cost and the local weights of the cut square
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.LogRatio
open Matrix Finset Set
open scoped Topology
noncomputable section

variable {m n i j k : ℕ} {a b r s t c p q K h z : ℝ}

def price (t : ℝ) : ∀ n, Cube n → ℝ :=
  Nat.rec (motive := fun n => Cube n → ℝ)
    (fun _ => (t-1)^2/2)
    (fun n v => Sum.elim (fun x => v x + t^2/2)
      (fun x => v x + t^2/2 + 2*(1+t) - (if n = 0 then 2 else 0)))

def rate (t : ℝ) : ∀ n, ℕ → Cube n → ℝ :=
  Nat.rec (motive := fun n => ℕ → Cube n → ℝ)
    (fun _ _ => t)
    (fun n v i => Nat.casesOn (motive := fun _ => Cube (n+1) → ℝ) i (fun _ => t)
      (fun j => Sum.elim (v j) (fun x => v j x + if j = 0 then 2 else 0)))

theorem rate_zero (t : ℝ) (n : ℕ) (x : Cube n) : rate t n 0 x = t := by
  cases n <;> rfl

theorem rate_two (t : ℝ) (n j : ℕ) (x : Cube n) :
    rate t n j x = t ∨ rate t n j x = t+2 := by
  induction n generalizing j with
  | zero => exact Or.inl rfl
  | succ n ih =>
    cases j with
    | zero => exact Or.inl rfl
    | succ j =>
      rcases x with x|x
      · exact ih j x
      · change rate t n j x + (if j = 0 then 2 else 0) = t ∨
          rate t n j x + (if j = 0 then 2 else 0) = t+2
        by_cases hj : j = 0
        · subst j; exact Or.inr (by rw [rate_zero,ite_eq_left rfl])
        simp only [ite_eq_right hj,add_zero]
        exact ih j x

theorem rate_head (t : ℝ) (n j : ℕ) (hj : j ≠ 1) (x : Cube n) :
    rate t n j (headFlip n x) = rate t n j x := by
  cases n with
  | zero => rfl
  | succ n =>
    cases j with
    | zero => rfl
    | succ j =>
      have h : (if j = 0 then (2:ℝ) else 0) = 0 := ite_eq_right (by omega)
      rcases x with x|x
      · exact (congrArg (rate t n j x + ·) h).trans (add_zero _)
      · exact ((congrArg (rate t n j x + ·) h).trans (add_zero _)).symm

theorem rate_fixed (t : ℝ) (n i j : ℕ) (h₁ : j ≠ i+1) (h₂ : j ≠ i+2) (x : Cube n) :
    rate t n j (edge n i x) = rate t n j x := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      cases i with
      | zero =>
        have h : (if j = 0 then (2:ℝ) else 0) = 0 := ite_eq_right (by omega)
        have h' := rate_head t n j (by omega)
        rcases x with x|x
        · exact (congrArg₂ (· + ·) (h' x) h).trans (add_zero _)
        · exact (h' x).trans ((congrArg (rate t n j x + ·) h).trans (add_zero _)).symm
      | succ i =>
        have h := ih i j (by omega) (by omega)
        rcases x with x|x
        · exact h x
        · exact congrArg (· + if j = 0 then (2:ℝ) else 0) (h x)

theorem price_head (ht : t ∈ Set.Icc 0 1) (n : ℕ) (x : Cube n) :
    price t n (headFlip n x) - price t n x ≤ 4 := by
  cases n with
  | zero => change (t-1)^2/2 - (t-1)^2/2 ≤ 4; linarith
  | succ n =>
    have aux : 0 ≤ (if n = 0 then (2:ℝ) else 0) ∧
        (if n = 0 then (2:ℝ) else 0) ≤ 2 := by split <;> norm_num
    rcases x with x|x
    · change price t n x + t^2/2 + 2*(1+t) - (if n = 0 then 2 else 0) -
        (price t n x + t^2/2) ≤ 4
      linarith only [ht.2,aux.1]
    · change price t n x + t^2/2 -
        (price t n x + t^2/2 + 2*(1+t) - (if n = 0 then 2 else 0)) ≤ 4
      linarith only [ht.1,aux.2]

theorem price_edge (ht : t ∈ Set.Icc 0 1) (n i : ℕ) (x : Cube n) :
    price t n (edge n i x) - price t n x ≤ 8 := by
  induction n generalizing i with
  | zero => change (t-1)^2/2 - (t-1)^2/2 ≤ 8; linarith
  | succ n ih =>
    cases i with
    | zero =>
      rcases x with x|x
      · change price t n (headFlip n x) + t^2/2 + 2*(1+t) - (if n = 0 then 2 else 0) -
          (price t n x + t^2/2) ≤ 8
        split <;> linarith only [price_head ht n x,ht.2]
      · change price t n (headFlip n x) + t^2/2 -
          (price t n x + t^2/2 + 2*(1+t) - (if n = 0 then 2 else 0)) ≤ 8
        split <;> linarith only [price_head ht n x,ht.1]
    | succ i =>
      rcases x with x|x
      · change price t n (edge n i x) + t^2/2 - (price t n x + t^2/2) ≤ 8
        linarith only [ih i x]
      · change price t n (edge n i x) + t^2/2 + 2*(1+t) - (if n = 0 then 2 else 0) -
          (price t n x + t^2/2 + 2*(1+t) - (if n = 0 then 2 else 0)) ≤ 8
        linarith only [ih i x]

open Real

structure Window (z t : ℝ) : Prop where
  hz : 1 ≤ z
  ht : t ∈ Set.Ioc 0 1
  ratio : t+2 ≤ exp (3*z) * t

theorem window_large (ht : t ∈ Set.Icc (1/8) 1) : Window 1 t := by
  refine ⟨le_rfl,⟨by linarith [ht.1],ht.2⟩,?_⟩
  rw [mul_one]
  linarith [mul_le_mul_of_nonneg_right exp_three (show 0 ≤ t by linarith [ht.1]),ht.1]

theorem window (hc : 0 < c) (hct : c ≤ t) (ht : t ≤ 1) :
    Window (1 - log c / 3) t := by
  have hz : 1 ≤ 1 - log c / 3 := by linarith [log_nonpos hc.le (hct.trans ht)]
  refine ⟨hz,⟨hc.trans_le hct,ht⟩,?_⟩
  rw [show 3*(1 - log c / 3) = 3 - log c by ring, exp_sub, exp_log hc]
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  have tpos := hc.trans_le hct
  nlinarith [mul_le_mul_of_nonneg_left hct (show 0 ≤ t+2 by linarith),
    mul_le_mul_of_nonneg_right exp_three tpos.le]

def chain (ht : Window z t) (n : ℕ) (s : ℝ) : System z n (Cube n) where
  hz := ht.hz
  E := edge n
  w := rate t n
  V x := price t n x - s^2/2
  invol i _ := edge_twice n i
  comm i j _ _ := edge_comm n i j
  lower i x := by
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    rcases rate_two t n i x with h|h <;> linarith only [congrArg (· * exp (3*z)) h,
      ht.ratio, ht.ht.1, exp_pos (3*z)]
  upper i x := by rcases rate_two t n i x with h|h <;> linarith [ht.ht.2]
  factor i x y := by
    have h : rate t n i x ≤ t+2 := by rcases rate_two t n i x with h|h <;> linarith
    have g : t ≤ rate t n i y := by rcases rate_two t n i y with g|g <;> linarith
    exact (h.trans ht.ratio).trans (mul_le_mul_of_nonneg_left g (exp_pos _).le)
  same i j _ _ := rate_fixed t n i j
  cost i _ x := by linarith only [price_edge ⟨ht.ht.1.le,ht.ht.2⟩ n i x]

end
end Theory.KitaevCut.LogRatio
