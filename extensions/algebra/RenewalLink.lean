import RenewalNorm

/-!
# From word charges to the chain

The signed charge `D e n` has a final diagonal term, including the one-bit
case where the virtual end operator of the recursion acts on a scalar.
That term costs at most `1 + e` at every length.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal
open Matrix Finset KitaevLimit
noncomputable section

def terminal (e : ℝ) : Word → ℝ
  | [] => e - 1
  | false :: w => terminal e w
  | true :: w => -terminal e w - 2 * empty w

def closing (e : ℝ) (f : Series) : Series := fun w => terminal e w * f w

variable (n : ℕ) (f : Series) (e : ℝ)

theorem terminal_abs (he : 0 ≤ e) (w : Word) : |terminal e w| ≤ 1+e := by
  induction w with
  | nil => rw [terminal, abs_le]; constructor <;> linarith
  | cons i w ih =>
    cases i
    · exact ih
    · cases w with
      | nil => rw [terminal, terminal, empty_nil, abs_le]; constructor <;> linarith
      | cons i w => rw [terminal, show empty (i :: w) = 0 from rfl, show (2:ℝ) * 0 = 0 by norm_num, sub_zero, abs_neg]; exact ih

theorem end_action (v : Cube n) :
    (T n *ᵥ layer n f) v = toggle f (word n v) + empty (word n v) * f (word n v) := by
  cases n with
  | zero => simp [T, layer, word]
  | succ n =>
    have h := fromBlocks_mulVec (0 : Matrix (Cube n) (Cube n) ℝ) (1 : Matrix (Cube n) (Cube n) ℝ)
      (1 : Matrix (Cube n) (Cube n) ℝ) (0 : Matrix (Cube n) (Cube n) ℝ) (layer (n+1) f)
    simp only [zero_mulVec, one_mulVec, zero_add, add_zero] at h
    cases v with
    | inl v =>
      refine (congrFun h (Sum.inl v)).trans ?_
      simp [word, toggle, empty]
      rfl
    | inr v =>
      refine (congrFun h (Sum.inr v)).trans ?_
      simp [word, toggle, empty]
      rfl

theorem action :
    D e n *ᵥ layer n f = layer n (charge e f + closing e f) := by
  induction n generalizing f with
  | zero =>
    funext v
    simp [D, layer, word, closing, terminal, smul_mulVec]
  | succ n ih =>
    have h := fromBlocks_mulVec (D e n) ((1*e) • (1 : Matrix (Cube n) (Cube n) ℝ))
      ((1*e) • (1 : Matrix (Cube n) (Cube n) ℝ)) (-D e n - (2 : ℝ) • T n) (layer (n+1) f)
    simp only [sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec] at h
    funext v
    cases v with
    | inl v =>
      refine (congrFun h (Sum.inl v)).trans ?_
      change (D e n *ᵥ layer n (tailAt false f)) v + (1*e) * f (true :: word n v) = _
      rw [ih]
      simp [layer, word, charge, closing, terminal, tailAt]
      ring
    | inr v =>
      refine (congrFun h (Sum.inr v)).trans ?_
      change (1*e) * f (false :: word n v) + (-(D e n *ᵥ layer n (tailAt true f)) v -
        2 * (T n *ᵥ layer n (tailAt true f)) v) = _
      rw [ih, end_action]
      simp [layer, word, charge, closing, terminal, tailAt]
      ring

theorem closing_bound (he : 0 ≤ e) : size n (closing e f) ≤ (1+e) * size n f := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by linarith) (size_nonneg ..), ?_⟩
  rw [mul_pow, size_sq]
  simp only [mass, layer, closing, mul_pow, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (terminal_abs e he _) _

theorem charge_bound (he : 0 ≤ e) {C : ℝ}
    (hc : size n (charge e f) ≤ C * size n f) :
    q (D e n) (layer n f) ≤ (C + (1+e))^2 * (layer n f ⬝ᵥ layer n f) := by
  rw [q, action, ← mass_dot, ← mass_dot, ← size_sq, ← size_sq, ← mul_pow]
  apply pow_le_pow_left₀ (size_nonneg ..)
  rw [_root_.add_mul]
  exact (size_add ..).trans (add_le_add hc (closing_bound _ _ _ he))

theorem uniform_zero {α e C : ℝ} (he : 0 < e) (ha : 0 < α) (hb : α < 1/2)
    (hr : 1-α = α*(1+e)) (f : Series) (hf : ∀ n : ℕ, 0 < size n f)
    (hc : ∀ n : ℕ, size n (charge e f) ≤ C * size n f) : densityE α = 0 := by
  have hn := density_nonneg (α := α) ⟨ha.le, hb.le⟩
  have upper (n : ℕ) : lineE α (n+1) ≤ Trial.slope α 1 * (C+(1+e))^2 + Trial.err α 1 := by
    have h := Trial.line_trial he ha hb hr (show (0:ℝ) < 1 by norm_num) n (layer n f)
    have hp : 0 < layer n f ⬝ᵥ layer n f := by
      rw [← mass_dot, ← size_sq]
      exact pow_pos (hf n) _
    apply le_of_mul_le_mul_right _ hp
    have hs : 0 ≤ Trial.slope α 1 := by unfold Trial.slope; positivity
    have ht := mul_le_mul_of_nonneg_left (charge_bound n f e he.le (hc n)) hs
    linarith only [ht,h]
  by_contra hz
  have hd := lt_of_le_of_ne hn (Ne.symm hz)
  obtain ⟨n,h⟩ := exists_nat_gt ((Trial.slope α 1 * (C+(1+e))^2 + Trial.err α 1 + 9/2) / densityE α)
  have hide := (div_lt_iff₀ hd).mp h
  have hl := (abs_le.mp (line_error ⟨ha.le,hb.le⟩ (show n+1 ≠ 0 by omega))).1
  push_cast at hl
  linarith only [hide, hl, upper n, hn]

end
end Theory.KitaevCut.Renewal
