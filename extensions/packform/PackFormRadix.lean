import KinkMatrixDiag

/-! Equality from a single evaluation of a row of bounded integers. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.PackForm
open KinkMatrix Matrix Finset
noncomputable section

variable {n i j m k : ℕ} {a b : ℤ}

abbrev base : ℤ := 2^96

noncomputable def stride : ℕ → ℤ
  | 0 => base
  | n+1 => stride n * stride n

noncomputable def probe : ∀ n, Cube n → ℤ
  | 0, _ => 1
  | n+1, i => Sum.elim (probe n) (fun j => stride n * probe n j) i

def evalRow (x : Cube n → ℤ) := total n (fun j => x j * probe n j)

theorem stride_pos (n : ℕ) : 0 < stride n := by
  induction n with
  | zero => norm_num [stride,base]
  | succ n ih => rw [stride]; exact mul_pos ih ih

theorem split (x : Cube (n+1) → ℤ) :
    evalRow x = evalRow (x ∘ Sum.inl) + stride n * evalRow (x ∘ Sum.inr) := by
  rw [evalRow,total]
  simp only [evalRow,total_eq,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro i _
    change x (.inr i) * (stride n * probe n i) = stride n * (x (.inr i) * probe n i)
    ring

theorem small {x : Cube n → ℤ} (h : ∀ j, |x j| < base) :
    |evalRow x| < stride n := by
  induction n with
  | zero => simpa [evalRow,total,probe,stride] using h ()
  | succ n ih =>
    have hl := ih (x := x ∘ Sum.inl) (fun j => h (.inl j))
    have hr := ih (x := x ∘ Sum.inr) (fun j => h (.inr j))
    have hr' : |evalRow (x ∘ Sum.inr)| ≤ stride n - 1 := by omega
    rw [split,stride]
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    rw [abs_mul,abs_of_pos (stride_pos n)]
    linarith only [hl,mul_le_mul_of_nonneg_left hr' (stride_pos n).le]

theorem vanish {x : Cube n → ℤ} (h : ∀ j, |x j| < base) (hz : evalRow x = 0) :
    ∀ j, x j = 0 := by
  induction n with
  | zero => intro j; cases j; simpa [evalRow,total,probe] using hz
  | succ n ih =>
    rw [split] at hz
    have hl := small (x := x ∘ Sum.inl) (fun j => h (.inl j))
    have hr : evalRow (x ∘ Sum.inr) = 0 := by
      by_contra hp
      have h1 : (1 : ℤ) ≤ |evalRow (x ∘ Sum.inr)| := by
        have := abs_pos.mpr hp
        omega
      have e : evalRow (x ∘ Sum.inl) = -(stride n * evalRow (x ∘ Sum.inr)) := by
        linarith only [hz]
      rw [e,abs_neg,abs_mul,abs_of_pos (stride_pos n)] at hl
      linarith only [hl,mul_le_mul_of_nonneg_left h1 (stride_pos n).le]
    rw [hr,mul_zero,add_zero] at hz
    intro j
    cases j with
    | inl j => exact ih (x := x ∘ Sum.inl) (fun k => h (.inl k)) hz j
    | inr j => exact ih (x := x ∘ Sum.inr) (fun k => h (.inr k)) hr j

theorem inject {x y : Cube n → ℤ} (h : ∀ j, |x j - y j| < base)
    (e : evalRow x = evalRow y) : x = y := by
  have he : evalRow (fun j => x j - y j) = 0 := by
    simp only [evalRow,total_eq,sub_mul,Finset.sum_sub_distrib] at e ⊢
    exact sub_eq_zero.mpr e
  funext j
  exact sub_eq_zero.mp (vanish h he j)

end
end Theory.KitaevCut.PackForm
