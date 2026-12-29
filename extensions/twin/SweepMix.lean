import SweepSmall
import Kitaev.Cut.Mix

/-! Convex combinations preserve the end bound at every coupling. -/
set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section
variable {h K kc a b : ℕ} {e₁ e₂ E₁ E₂ d₁ d₂ c₁ c₂ : ℝ} {r₁ r₂ : ℕ → ℝ}

/-- **Averaging two cut certificates.** The price is `D` per site, of order `(e₂-e₁)²/4`. -/
def EndRamp.mix (A : EndRamp h K kc a b e₁ E₁ d₁ c₁ r₁) (B : EndRamp h K kc a b e₂ E₂ d₂ c₂ r₂) (h1 : 1 ≤ h) (ha : 0 < a) (hb : 0 < b)
    {t D : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (hD : t*(1-t)*(e₂-e₁)^2*(1+1/((a:ℝ)+b)) ≤ D) :
    EndRamp h K kc a b ((1-t)*e₁+t*e₂) ((1-t)*E₁+t*E₂) ((1-t)*d₁+t*d₂+D) ((1-t)*c₁+t*c₂+h*D) (fun s => (1-t)*r₁ s+t*r₂ s+D) where
  S q x y := (1-t) * A.S q x y + t * B.S q x y + h*D * one x y
  Λ q x y := (1-t) * A.Λ q x y + t * B.Λ q x y
  P q k x y := (1-t) * A.P q k x y + t * B.P q k x y
  R q k x y := (1-t) * A.R q k x y + t * B.R q k x y
  CL k x y := (1-t) * A.CL k x y + t * B.CL k x y
  CR k x y := (1-t) * A.CR k x y + t * B.CR k x y
  sΛ q := EndBound.mix (A.sΛ q) (B.sΛ q) t0 t1
  P0 q := by simp only [A.P0, B.P0]; funext x y; ring
  R0 q := by simp only [A.R0, B.R0]; funext x y; ring
  L0 := by simp only [A.L0, B.L0]; funext x y; ring
  C0 := by simp only [A.C0, B.C0]; funext x y; ring
  flatB := by
    have ab : (0:ℝ) < (a:ℝ)+b := by positivity
    have d0 : 0 ≤ t*(1-t)*(e₂-e₁)^2 := mul_nonneg (mul_nonneg t0 (by linarith)) (sq_nonneg _)
    have : 0 ≤ t*(1-t)*(e₂-e₁)^2 * (1/((a:ℝ)+b)) := by positivity
    refine Psd_mix4 (s := 1-t) (t := t) (m := D - t*(1-t)*(e₂-e₁)^2) (r := 0) (by linarith) t0 (by linarith) le_rfl A.flatB B.flatB (Psd_one _) fun x y => ?_
    rw [bond_mix, lft3, rgt3]; ring
  flatL k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.flatL k hk) (B.flatL k hk) fun x y => ?_
    rw [rgt_mix, lft_mix]; ring
  segB s hs σ hσ := by
    have ab : (0:ℝ) < (a:ℝ)+b := by positivity
    have δ0 : 0 ≤ t*(1-t)*(e₂-e₁)^2 := mul_nonneg (mul_nonneg t0 (by linarith)) (sq_nonneg _)
    set co : ℝ := 1 - ((s+σ:ℕ) * a - (if s+σ = 2 then (a:ℝ)-b else 0))/((a:ℝ)+b) + 1/((a:ℝ)+b) with hco
    have cb : co ≤ 1+1/((a:ℝ)+b) := by
      have : 0 ≤ ((s+σ:ℕ) * a - (if s+σ = 2 then (a:ℝ)-b else 0))/((a:ℝ)+b) := by
        refine div_nonneg ?_ ab.le
        split_ifs with q
        · rw [q]; push_cast; linarith
        · rw [sub_zero]; positivity
      rw [hco]; linarith
    have hm : 0 ≤ D - co*(t*(1-t)*(e₂-e₁)^2) := by
      have := mul_le_mul_of_nonneg_left cb δ0
      linarith
    refine Psd_mix4 (s := 1-t) (t := t) (m := D - co*(t*(1-t)*(e₂-e₁)^2)) (r := 0)
      (by linarith) t0 hm le_rfl (A.segB s hs σ hσ) (B.segB s hs σ hσ) (Psd_one _) fun x y => ?_
    rw [bond_mix, lft3, rgt3, rgt3, rgt3, ← hco]
    split_ifs <;> ring
  segL s hs σ hσ k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.segL s hs σ hσ k hk) (B.segL s hs σ hσ k hk) fun x y => ?_
    rw [rgt_mix, rgt_mix, rgt_mix, lft_mix]; split_ifs <;> ring
  left := by
    have δ0 : 0 ≤ t*(1-t)*(e₂-e₁)^2 := mul_nonneg (mul_nonneg t0 (by linarith)) (sq_nonneg _)
    have ab : (0:ℝ) < (a:ℝ)+b := by positivity
    have : 0 ≤ t*(1-t)*(e₂-e₁)^2 * (1/((a:ℝ)+b)) := by positivity
    refine Psd_mix4 (s := 1-t) (t := t) (m := h*(D - t*(1-t)*(e₂-e₁)^2)) (r := 0) (by linarith) t0 (mul_nonneg (by positivity) (by linarith)) le_rfl
      A.left B.left (Psd_one _) fun x y => ?_
    have s : ∑ i ∈ Icc 1 (h-1), bond (1+((1-t)*e₁+t*e₂)) i x y = (1-t) * ∑ i ∈ Icc 1 (h-1), bond (1+e₁) i x y +
        t * ∑ i ∈ Icc 1 (h-1), bond (1+e₂) i x y - (h-1)*(t*(1-t)*(e₂-e₁)^2 * one x y) := by
      simp only [bond_mix, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul]
      rw [show h-1+1-1 = h-1 by omega, Nat.cast_sub h1]; push_cast; ring
    rw [s]; ring
  levL k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.levL k hk) (B.levL k hk) fun x y => ?_
    rw [rgt_mix]; ring
  right := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 A.right B.right fun x y => ?_
    ring
  levR k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.levR k hk) (B.levR k hk) fun x y => ?_
    rw [lft_mix]; ring

/-- The same for the hard right end. -/
def EndHard.mix {A : EndRamp h K kc a b e₁ E₁ d₁ c₁ r₁} {B : EndRamp h K kc a b e₂ E₂ d₂ c₂ r₂} {q₁ q₂ : ℝ} (X : EndHard A q₁) (Y : EndHard B q₂)
    (h1 : 1 ≤ h) (ha : 0 < a) (hb : 0 < b) {t D : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (hD : t*(1-t)*(e₂-e₁)^2*(1+1/((a:ℝ)+b)) ≤ D) :
    EndHard (A.mix B h1 ha hb t0 t1 hD) ((1-t)*q₁+t*q₂+(h+2)*D) where
  X k x y := (1-t) * X.X k x y + t * Y.X k x y
  X0 := by simp only [X.X0, Y.X0]; funext x y; ring
  right := by
    have δ0 : 0 ≤ t*(1-t)*(e₂-e₁)^2 := mul_nonneg (mul_nonneg t0 (by linarith)) (sq_nonneg _)
    have ab : (0:ℝ) < (a:ℝ)+b := by positivity
    have : 0 ≤ t*(1-t)*(e₂-e₁)^2 * (1/((a:ℝ)+b)) := by positivity
    refine Psd_mix4 (s := 1-t) (t := t) (m := 2*(D - t*(1-t)*(e₂-e₁)^2)) (r := 0) (by linarith) t0 (by linarith) le_rfl X.right Y.right (Psd_one _) fun x y => ?_
    show _ + last _ h x y - ((1-t) * A.S 0 x y + t * B.S 0 x y + h*D * one x y) - _ = _
    rw [last_mix]; ring
  lev k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (X.lev k hk) (Y.lev k hk) fun x y => ?_
    show lft _ x y + ((1-t) * A.P 0 k x y + t * B.P 0 k x y) - _ = _
    rw [lft_mix]; ring
  short k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (X.short k hk) (Y.short k hk) fun x y => ?_
    show ((1-t) * A.CL k x y + t * B.CL k x y) + _ = _
    ring

end
end Theory.KitaevCut.Window
