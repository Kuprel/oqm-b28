import InsetThirdsForms

/-!
# The first two changes of radius

After the solve on the outer circle, the next two inverse bounds
can be reduced by the linear interpolation factors 11/12 and 35/36
when the ratio of the outer to inner bound is at most three quarters.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Newton.Window
open Filter Topology Finset
noncomputable section

def x : ℕ → ℝ
  | 0 => 0.268
  | 1 => 0.1376
  | 2 => 0.0698
  | 3 => 0.033
  | 4 => 0.0106
  | n+5 => 0.0013 * (1/2)^n

def total (j : ℕ) : ℝ := ∑ i ∈ range j, x i

def loss (j : ℕ) : ℝ := 2 * (x j + 0.867 * total j)


def factor : ℕ → ℝ
  | 0 => 11/12
  | 1 => 35/36
  | _+2 => 1

theorem factor_pos (i : ℕ) : 0 < factor i := by
  match i with
  | 0 | 1 | _+2 => norm_num [factor]

theorem factor_le (i : ℕ) : factor i ≤ 1 := by
  match i with
  | 0 | 1 | _+2 => norm_num [factor]

theorem x_pos (j : ℕ) : 0 < x j := by
  match j with
  | 0 | 1 | 2 | 3 | 4 => norm_num [x]
  | j+5 => rw [x]; positivity

theorem x_limit : Tendsto x atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 5]
  simpa [x] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 0.0013

theorem total_succ (j : ℕ) : total (j+1) = total j + x j := sum_range_succ _ j

theorem total_nonneg (j : ℕ) : 0 ≤ total j :=
  sum_nonneg fun _ _ => (x_pos _).le

theorem tail_half (j : ℕ) : x (j+5+1) = x (j+5)/2 := by
  rw [show j+5+1 = j+1+5 by omega, x, x, pow_succ]
  ring

theorem tail_bound (j : ℕ) : total (j+5) + 2*x (j+5) < 0.522 := by
  induction j with
  | zero => norm_num [total, x, Finset.sum_range_succ]
  | succ j ih =>
    rw [show j+1+5 = j+5+1 by omega, total_succ, tail_half]
    linarith

theorem x_total (j : ℕ) : total j + x j < 0.522 := by
  match j with
  | 0 | 1 | 2 | 3 | 4 => norm_num [total, x, Finset.sum_range_succ]
  | j+5 => linarith [tail_bound j, x_pos (j+5)]

theorem loss_pos (j : ℕ) : 0 < loss j := by
  unfold loss
  have := x_pos j
  have := total_nonneg j
  positivity

theorem safe (j : ℕ) : 0.06 < 1 - loss j := by

  match j with
  | 0 | 1 | 2 | 3 | 4 => norm_num [loss, total, x, Finset.sum_range_succ]
  | j+5 =>
    have hx : x (j+5) ≤ 0.0013 := by
      rw [x]
      exact mul_le_of_le_one_right (by norm_num)
        (pow_le_one₀ (by norm_num) (by norm_num))
    unfold loss
    linarith [x_total (j+5)]

theorem transition (j : ℕ) :
    factor j * 1.063 * (x j)^2 ≤ (1 - loss j * factor j) * x (j+1) := by
  match j with
  | 0 | 1 | 2 | 3 | 4 => norm_num [loss, total, x, factor, Finset.sum_range_succ]
  | j+5 =>
    rw [show factor (j+5) = 1 from rfl, one_mul, mul_one]
    have hx : x (j+5) ≤ 0.0013 := by
      rw [x]
      exact mul_le_of_le_one_right (by norm_num)
        (pow_le_one₀ (by norm_num) (by norm_num))
    have hk := x_pos (j+5)
    rw [tail_half]
    have hu : 1.063 * x (j+5) ≤ (1 - loss (j+5)) / 2 := by
      linarith [safe (j+5)]
    nlinarith [mul_le_mul_of_nonneg_right hu hk.le]

section
variable {e B M : ℝ} {i j : ℕ} {u W : Series}

def increment (M B : ℝ) (i : ℕ) := x i / (M*B*Thirds.scale i)

def remainder (M B : ℝ) (i : ℕ) := 0.613*B*Thirds.scale i*(increment M B i)^2

theorem remainder_bound (hs : SplitBounds e B) (hu : Step u)
    (bu : AtMost (Thirds.radius i) (increment M B i) u) :
    AtMost (Thirds.radius (i+1)) (remainder M B i) (bil e u u) := by
  have h := Thirds.scale_gap i i le_rfl
  simp only [Thirds.discount, ↓reduceIte, one_mul] at h
  exact hs.same (Thirds.radius_gt _).le (Thirds.radius_lt i) (Thirds.radius_top i) (Thirds.scale_pos i).le h hu bu

theorem change_bound (hs : SplitBounds e B) (hM : 0 < M) (hB : 0 < B)
    (h : i ≤ j) (hw : Decays W) (hu : Step u)
    (bu : AtMost (Thirds.radius i) (increment M B i) u) :
    DeltaAt e (Thirds.radius (j+1)) (2 * Thirds.discount i j * x i / M) W (W+u) := by
  intro b v hv bv
  have ht := (Thirds.radius_lt j).trans_le (Thirds.radius_anti h)
  obtain ⟨h1,h2⟩ := hs.mixed (Thirds.radius_gt _).le ht (Thirds.radius_top i)
    (mul_pos (Thirds.discount_pos i j) (Thirds.scale_pos i)).le (Thirds.scale_gap i j h) hu hv bu bv
  rw [derivG_change e v hw (bu.weighted.decay (Thirds.radius_one i)), add_sub_cancel_left]
  apply (h1.add h2 (Thirds.radius_pos _)).enlarge
  apply le_of_eq
  unfold increment
  have := Thirds.scale_pos i
  field_simp
  ring

end

variable {M B N R : ℝ}

theorem increment_le (hm : 1 ≤ M) (hb : 1 ≤ B) (j : ℕ) : increment M B j ≤ x j :=
  div_le_self (x_pos _).le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm hb) (Thirds.scale_one _))

theorem remainder_le (hm : 1 ≤ M) (hb : 1 ≤ B) (j : ℕ) : remainder M B j ≤ x j := by
  have hm0 : 0 < M := by linarith
  have hb0 : 0 < B := by linarith
  have hs := Thirds.scale_pos j
  have hu : x j < 1 := by linarith [x_total j, total_nonneg j]
  have hv : x j ≤ M := hu.le.trans hm
  have hi : 0 ≤ increment M B j := by unfold increment; have := x_pos j; positivity
  have he : 0.613*B*Thirds.scale j*increment M B j = 0.613 * x j / M := by
    unfold increment
    field_simp
  rw [remainder, pow_two, ← mul_assoc, he]
  refine (mul_le_of_le_one_left hi ?_).trans (increment_le hm hb j)
  rw [div_le_iff₀ hm0]
  linarith [x_pos j]

theorem initial_step (hm : 0 < M) (hb : 0 < B) (h : M*N*B*32*R ≤ 0.268) :
    N*R ≤ increment M B 0 := by
  rw [increment, x, Thirds.scale, pow_zero, mul_one, le_div_iff₀ (by positivity)]
  linarith


theorem margin (j : ℕ) : 0 < 1 - loss j * factor j := by
  have := mul_le_of_le_one_right (loss_pos j).le (factor_le j)
  linarith [safe j]

theorem safe_scaled (hm : 0 < M) (j : ℕ) : loss j / M * (M * factor j) < 1 := by
  rw [← mul_assoc, div_mul_cancel₀ _ hm.ne']
  linarith [margin j]

theorem budget (hm : 0 < M) (hb : 0 < B) (j : ℕ) :
    (M * factor j / (1 - loss j/M * (M * factor j))) * remainder M B j ≤
    increment M B (j+1) := by
  have hd := margin j
  have hs := Thirds.scale_pos j
  have ht : factor j * (1.733 * 0.613) * (x j)^2 ≤ (1 - loss j * factor j) * x (j+1) :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by norm_num : (1.733:ℝ)*0.613 ≤ 1.063) (factor_pos j).le)
      (sq_nonneg _)) (transition j)
  rw [← mul_assoc (loss j/M) M, div_mul_cancel₀ _ hm.ne']
  unfold remainder increment
  rw [Thirds.scale_succ]
  rw [mul_comm (loss j) (factor j)] at hd ⊢
  field_simp
  linarith

theorem remainder_limit (hm : 1 ≤ M) (hb : 1 ≤ B) :
    Tendsto (remainder M B) atTop (𝓝 0) := by
  have hb0 : 0 < B := by linarith
  refine squeeze_zero (fun j => ?_) (remainder_le hm hb) x_limit
  unfold remainder
  have := Thirds.scale_pos j
  positivity

end
end Theory.KitaevCut.Inset.Newton.Window
