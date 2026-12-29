import DualMask

/-! A contribution at one level of the window inequalities occurs once at each possible start. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Window.Dual
open Finset
noncomputable section

def atLevel (i k : ℕ) (A : Mat) : Mat := fun x y => if k = i then A x y else 0

def levels (n o h K : ℕ) (A : ℕ → Mat) (m : ℕ) (φ : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (min K (m-1)), Q n (o+m-2-k) (h+1+k+2) (A (k+1)) φ

theorem one_level {n o h K i : ℕ} (hi : 1 ≤ i) (hk : i ≤ K) (M : Mat) (φ : ℕ → ℝ) (m : ℕ) :
    levels n o h K (fun k => atLevel i k M) m φ =
      if i < m then Q n (o+(m-1-i)) (h+i+2) M φ else 0 := by
  unfold levels
  dsimp only
  split_ifs with d
  · rw [sum_eq_single (i-1)]
    · rw [show i-1+1 = i by omega, show atLevel i i M = M from funext fun x => funext fun y =>
        ite_eq_left rfl, show h+1+(i-1)+2 = h+i+2 by omega, show o+m-2-(i-1) = o+(m-1-i) by omega]
    · intro k _ ne
      rw [show atLevel i (k+1) M = fun _ _ => (0:ℝ) from funext fun x => funext fun y =>
        ite_eq_right (by omega), Q_zero]
    · exact fun h => absurd (mem_range.2 (by omega)) h
  · exact sum_eq_zero fun k hk => by
      have := mem_range.1 hk
      rw [show atLevel i (k+1) M = fun _ _ => (0:ℝ) from funext fun x => funext fun y =>
        ite_eq_right (by omega), Q_zero]

theorem level_sum {n o h K i nr : ℕ} (hi : 1 ≤ i) (hk : i ≤ K) (M : Mat) (φ : ℕ → ℝ) :
    ∑ m ∈ Icc 1 (i+nr), levels n o h K (fun k => atLevel i k M) m φ =
      ∑ j ∈ range nr, Q n (o+j) (h+i+2) M φ := by
  rw [sum_Icc_range']
  simp only [one_level hi hk M φ]
  rw [sum_range_add, sum_eq_zero fun j hj => ite_eq_right (by have := mem_range.1 hj; omega), zero_add]
  exact sum_congr rfl fun j _ => by
    rw [ite_eq_left (by omega), show i+j+1-1-i = j by omega]

theorem two_sum {n o h K i nr : ℕ} (hi : 1 ≤ i) (hk : i+1 ≤ K) (A B : Mat) (φ : ℕ → ℝ) :
    ∑ m ∈ Icc 1 (i+1+nr), levels n o h K (fun k x y =>
        atLevel i k A x y + atLevel (i+1) k B x y) m φ =
      Q n o (h+i+2) A φ + ∑ j ∈ range nr,
        (Q n (o+1+j) (h+i+2) A φ + Q n (o+j) (h+i+3) B φ) := by
  simp only [levels, Q_add, sum_add_distrib]
  have a := level_sum (n := n) (o := o) (h := h) (K := K) (nr := nr+1) hi (by omega) A φ
  have b := level_sum (n := n) (o := o) (h := h) (K := K) (nr := nr) (by omega : 1 ≤ i+1) hk B φ
  rw [show i+(nr+1) = i+1+nr by omega] at a
  unfold levels at a b
  rw [a, b, Finset.sum_range_succ', show h+(i+1)+2 = h+i+3 by omega]
  have eq : ∑ j ∈ range nr, Q n (o+(j+1)) (h+i+2) A φ = ∑ j ∈ range nr, Q n (o+1+j) (h+i+2) A φ :=
    sum_congr rfl fun j _ => by rw [show o+(j+1) = o+1+j by omega]
  rw [eq]
  simp only [Nat.add_zero]
  rw [add_comm _ (Q n o (h+i+2) A φ), add_assoc]

theorem initial {e dν : ℝ} (he : 0 < e) (hd : 0 ≤ dν) {n o r : ℕ}
    (hn : o+(r+3) ≤ n) {T : Mat} (ht : ∀ x < 2^(r+3), ∀ y < 2^(r+3), touch (1+e) r x y ≤ T x y)
    {φ : ℕ → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    Q n o (r+3) (fun x y => dν*fullM r x y - T x y) φ ≤ dν * ∑ x ∈ range (2^n), φ x^2 := by
  rw [Q_sub (M := fun x y => dν*fullM r x y), Q_smul, Q_fullM hn]
  have a := Q_mono (n := n) (lo := o) ht hφ
  rw [Q_touch hn] at a
  have b : 0 ≤ runN (1+e) n o r φ := by
    refine sum_nonneg fun k _ => sum_nonneg fun x _ => ?_
    have s : 0 ≤ 1+e-sl x k := by linarith [sl_le x k]
    exact mul_nonneg (mul_nonneg s (abs_nonneg _)) (mul_nonneg (hφ _) (hφ _))
  refine le_trans (sub_le_self _ (b.trans a)) (mul_le_mul_of_nonneg_left ?_ hd)
  exact sum_le_sum fun x _ => by unfold emp; split <;> simp [sq_nonneg]

end
end Theory.KitaevCut.Window.Dual
