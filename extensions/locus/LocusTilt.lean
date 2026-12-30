import LocusMode

/-!
# An exponential bound for a coefficient away from its center
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Locus
open Return Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k i j L : ℕ} {x y u v e s t r a b p : ℝ}


theorem tilt_factor (hx : 0 ≤ x) (hy : 0 < y) (i : ℕ) :
    x^i ≤ y^i * Real.exp ((i:ℝ)*(x/y-1)) := by
  have h : x ≤ y*Real.exp (x/y-1) := by
    have hh := Real.add_one_le_exp (x/y-1)
    rw [sub_add_cancel] at hh
    rw [mul_comm]
    exact (div_le_iff₀ hy).mp hh
  rw [Real.exp_natCast_mul,← mul_pow]
  exact pow_le_pow_left₀ hx h _

theorem tilt (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) (L i : ℕ) :
    weight L i x ≤ weight L i y * Real.exp
      ((i:ℝ)*(x/y-1) + ((L-i:ℕ):ℝ)*((1-x)/(1-y)-1)) := by
  have h := mul_le_mul (tilt_factor hx.1 hy.1 i)
    (tilt_factor (sub_nonneg.mpr hx.2) (sub_pos.mpr hy.2) (L-i))
    (pow_nonneg (sub_nonneg.mpr hx.2) _) (by have := hy.1; positivity)
  have h₁ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (L.choose i))
  rw [Real.exp_add]
  unfold weight
  exact le_trans (by rw [mul_assoc]) (le_trans h₁ (by ring_nf; exact le_rfl))

theorem exponent (hy : y ∈ Ioo (0:ℝ) 1) (he : y = (x+u)/2)
    (hi : i ≤ L) (hu : (L:ℝ)*u = i) :
    (i:ℝ)*(x/y-1) + ((L-i:ℕ):ℝ)*((1-x)/(1-y)-1) ≤ -(L:ℝ)*(x-u)^2 := by
  have h₁ := hy.1
  have h₂ := sub_pos.mpr hy.2
  rw [Nat.cast_sub hi,← hu]
  have ht : (L:ℝ)*u*(x/y-1) + ((L:ℝ)-L*u)*((1-x)/(1-y)-1) =
      (-(L:ℝ)*(x-u)^2)/(4*y*(1-y)) := by
    field_simp
    rw [he]
    ring
  rw [ht,div_le_iff₀ (by positivity)]
  have h : 4*y*(1-y) ≤ 1 := by nlinarith [sq_nonneg (2*y-1)]
  simpa only [mul_one] using mul_le_mul_of_nonpos_left h
    (show -(L:ℝ)*(x-u)^2 ≤ 0 from mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg _)) (sq_nonneg _))

theorem concentration (hL : 0 < L) (hi : i ≤ L) (hx : x ∈ Ioo (0:ℝ) 1) :
    weight L i x ≤ Real.exp (-(L:ℝ)*(x-node L i)^2) := by
  let y := (x+node L i)/2
  have hu := node_mem hi
  have hy : y ∈ Ioo (0:ℝ) 1 := by
    dsimp [y]
    exact ⟨by linarith [hx.1,hu.1],by linarith [hx.2,hu.2]⟩
  apply le_trans (tilt (Ioo_subset_Icc_self hx) hy L i)
  apply le_trans (mul_le_of_le_one_left (Real.exp_pos _).le
    (weight_le_one (Ioo_subset_Icc_self hy) hi))
  exact Real.exp_le_exp.mpr (exponent hy rfl hi (node_eq hL i))

theorem exp_four : 30 ≤ Real.exp 4 := by
  have h : (5/2:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h₁ := pow_le_pow_left₀ (by norm_num) h.le 4
  rw [← Real.exp_natCast_mul] at h₁
  norm_num at h₁
  linarith

theorem far_weight (hn : 0 < n) (hi : i ≤ size n) (hx : x ∈ Ioo (0:ℝ) 1)
    (hd : 1 ≤ (n:ℝ)*(x-node (size n) i)^2) : weight (size n) i x ≤ 1/(30:ℝ)^n := by
  have ha := concentration (size_pos hn) hi hx
  have he : -(size n:ℝ)*(x-node (size n) i)^2 ≤ (n:ℝ)*(-4) := by
    rw [size_real]
    nlinarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n)]
  apply le_trans ha
  apply le_trans (Real.exp_le_exp.mpr he)
  rw [Real.exp_natCast_mul,Real.exp_neg,inv_pow,one_div]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_left₀ (by norm_num) exp_four _)

end
end Theory.KitaevCut.Locus
