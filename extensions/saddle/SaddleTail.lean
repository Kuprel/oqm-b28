import SaddleGaussian

/-!
# Comparing two arrays by fixed increments and small tails
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Saddle
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {x y w d g M : ℝ} {l : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {E : Type} [NormedAddCommGroup E]

def Small (D : ℕ → ℕ → E) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ k in atTop, ‖D j k‖ < ε

theorem small_sub {D F : ℕ → ℕ → E} (hD : Small D) (hF : Small F) :
    Small (fun j k => D j k - F j k) := by
  intro ε hε
  filter_upwards [hD _ (half_pos hε),hF _ (half_pos hε)] with j hj hj'
  filter_upwards [hj,hj'] with k hk hk'
  exact (norm_sub_le _ _).trans_lt ((add_lt_add hk hk').trans_eq (add_halves ε))

theorem finish {D : ℕ → ℕ → E} (hD : Small D)
    (hd : ∀ j, Tendsto (fun k => D j k - D (j+1) k) atTop (𝓝 0)) :
    Tendsto (D 0) atTop (𝓝 0) := by
  have he (j : ℕ) : Tendsto (fun k => D 0 k - D j k) atTop (𝓝 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      simpa only [sub_add_sub_cancel,add_zero] using ih.add (hd j)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := (hD _ (half_pos hε)).exists
  filter_upwards [hj,Metric.tendsto_nhds.mp (he j) _ (half_pos hε)] with k hk hk'
  rw [dist_zero_right] at hk' ⊢
  exact (norm_le_norm_sub_add _ (D j k)).trans_lt
    ((add_lt_add hk' hk).trans_eq (add_halves ε))

def push (U X : Matrix ι ι ℂ) := U * X * Uᵀ
def cost (M : ℝ) (P U : Matrix ι ι ℂ) :=
  ‖U-P‖ * M * ‖Uᵀ‖ + ‖P‖ * M * ‖Uᵀ-Pᵀ‖

theorem cost_cont (M : ℝ) (P : Matrix ι ι ℂ) : Continuous (cost M P) := by
  have hc : Continuous (fun U : Matrix ι ι ℂ => Uᵀ) := continuous_id.matrix_transpose
  exact (((continuous_id.sub continuous_const).norm.mul continuous_const).mul hc.norm).add
    (continuous_const.mul (hc.sub continuous_const).norm)

theorem cost_bound {P U X : Matrix ι ι ℂ} (hp : push P X = 0) (hx : ‖X‖ ≤ M) :
    ‖push U X‖ ≤ cost M P U := by
  have h : push U X = (U-P) * X * Uᵀ + P * X * (Uᵀ-Pᵀ) := by
    unfold push at *
    rw [sub_mul,sub_mul,mul_sub,hp]
    abel
  have h1 (A B : Matrix ι ι ℂ) : ‖A * X * B‖ ≤ ‖A‖ * M * ‖B‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (norm_nonneg _))
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (h1 _ _) (h1 _ _))

theorem small_push {U : ℕ → Matrix ι ι ℂ} {P Q : Matrix ι ι ℂ}
    {X : ℕ → ℕ → Matrix ι ι ℂ}
    (hu : Tendsto U atTop (𝓝 Q)) (hp : Tendsto (fun l : ℕ => Q^l) atTop (𝓝 P))
    (hz : ∀ l k, push P (X l k) = 0)
    (hb : ∀ l, ∀ᶠ k in atTop, ‖X l k‖ ≤ M) :
    Small (fun l k => push ((U k)^l) (X l k)) := by
  intro ε hε
  have ht : Tendsto (fun l : ℕ => cost M P (Q^l)) atTop (𝓝 0) := by
    have he : cost M P P = 0 := by simp [cost]
    rw [← he]
    exact ((cost_cont M P).tendsto P).comp hp
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with l hl
  have hh : Tendsto (fun k => cost M P ((U k)^l)) atTop (𝓝 (cost M P (Q^l))) :=
    ((cost_cont M P).tendsto _).comp (hu.pow l)
  filter_upwards [hb l,hh.eventually (gt_mem_nhds hl)] with k hk hk'
  exact (cost_bound (hz l k) hk).trans_lt hk'

omit [DecidableEq ι] in
theorem small_scale {D : ℕ → ℕ → Matrix ι ι ℂ} (hD : Small D) (a : ℂ) :
    Small (fun j k => a • D j k) := by
  intro ε hε
  have h : 0 < ‖a‖+1 := by positivity
  filter_upwards [hD _ (div_pos hε h)] with j hj
  filter_upwards [hj] with k hk
  rw [norm_smul,mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt
    ((lt_div_iff₀ h).mp hk)

end
end Theory.KitaevCut.Saddle
