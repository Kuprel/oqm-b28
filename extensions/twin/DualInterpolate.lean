import DualNoise
import FieldInterpolate

/-! Interpolating the two end operators. The Gram terms give a positive
correction with coefficient t(1-t) at both ends. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

theorem Dual.channel_mix {A B V : Mat} {r kr k : ℕ} {a b d h t : ℝ} (x y : ℕ) :
    Dual.channel (fun u v => (1-t)*A u v + t*B u v) V r kr ((1-t)*a+t*b) ((1-t)*d+t*h) k x y =
    (1-t)*Dual.channel A V r kr a d k x y + t*Dual.channel B V r kr b h k x y := by
  have m : Dual.mask (Dual.reward ((1-t)*a+t*b) V) = fun u v =>
      (1-t)*Dual.mask (Dual.reward a V) u v + t*Dual.mask (Dual.reward b V) u v := by
    funext u v
    simp only [Dual.mask, Dual.reward_mix]
    split_ifs <;> ring
  unfold Dual.channel Dual.atLevel
  rw [m, rgt_mix]
  split_ifs <;> ring

variable {V : Mat}
variable {l q h K kr r p : ℕ} {e₁ e₂ C n₁ n₂ m₁ m₂ : ℝ} {c₁ c₂ : Fin 3 → ℝ}

/-- **Averaging two noise certificates.** -/
def DualCert.mix (A : DualCert l q h K kr r p e₁ C n₁ m₁ (c₁ 0) (c₁ 1) (c₁ 2) V) (B : DualCert l q h K kr r p e₂ C n₂ m₂ (c₂ 0) (c₂ 1) (c₂ 2) V)
    {t D : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (hC : 0 ≤ C) (hD : C*(t*(1-t)*(e₂-e₁)^2) ≤ D) :
    DualCert l q h K kr r p ((1-t)*e₁+t*e₂) C ((1-t)*n₁+t*n₂+D) ((1-t)*m₁+t*m₂)
      ((1-t)*c₁ 0+t*c₂ 0+(h-1:ℕ)*D) ((1-t)*c₁ 1+t*c₂ 1+2*D) ((1-t)*c₁ 2+t*c₂ 2+4*D) V where
  S x y := (1-t) * A.S x y + t * B.S x y + (-((h-1-p:ℕ)*D)) * one x y
  P k x y := (1-t) * A.P k x y + t * B.P k x y
  R k x y := (1-t) * A.R k x y + t * B.R k x y
  CL k x y := (1-t) * A.CL k x y + t * B.CL k x y
  CR k x y := (1-t) * A.CR k x y + t * B.CR k x y
  SL x y := (1-t) * A.SL x y + t * B.SL x y
  SR x y := (1-t) * A.SR x y + t * B.SR x y
  Λl x y := (1-t) * A.Λl x y + t * B.Λl x y
  Λr x y := (1-t) * A.Λr x y + t * B.Λr x y
  T x y := (1-t) * A.T x y + t * B.T x y
  hl := A.hl
  l3 := A.l3
  wid := A.wid
  hp := A.hp
  hk := A.hk
  P0 := by simp only [A.P0, B.P0]; funext x y; ring
  R0 := by simp only [A.R0, B.R0]; funext x y; ring
  L0 := by simp only [A.L0, B.L0]; funext x y; ring
  C0 := by simp only [A.C0, B.C0]; funext x y; ring
  bot := by
    refine Psd_mix4 (s := 1-t) (t := t) (m := D - C*(t*(1-t)*(e₂-e₁)^2)) (r := 0) (by linarith) t0 (by linarith) le_rfl A.bot B.bot (Psd_one _) fun x y => ?_
    rw [bond_mix, lft3, rgt3]; ring
  tch x hx y hy := by
    rw [touch_mix]
    exact add_le_add (mul_le_mul_of_nonneg_left (A.tch x hx y hy) (by linarith)) (mul_le_mul_of_nonneg_left (B.tch x hx y hy) t0)
  lev k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.lev k hk) (B.lev k hk) fun x y => ?_
    rw [rgt_mix, lft_mix, Dual.channel_mix]; ring
  levL k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.levL k hk) (B.levL k hk) fun x y => ?_
    rw [rgt_mix]; ring
  levR k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.levR k hk) (B.levR k hk) fun x y => ?_
    rw [lft_mix]; ring
  sl i hi j hj := by dsimp only; rw [A.sl i hi j hj, B.sl i hi j hj]
  sr i hi j hj := by dsimp only; rw [A.sr i hi j hj, B.sr i hi j hj]; ring
  left := by
    have hp := A.hp
    refine Psd_mix4 (s := 1-t) (t := t) (m := p*(D - C*(t*(1-t)*(e₂-e₁)^2))) (r := 0) (by linarith) t0 (mul_nonneg (by positivity) (by linarith)) le_rfl
      A.left B.left (Psd_one _) fun x y => ?_
    rw [bonds_mix, rgt_mix]
    have : ((h-1:ℕ):ℝ) = ((h-1-p:ℕ):ℝ) + p := by rw [← Nat.cast_add]; congr 1; omega
    rw [this, show p+1-1 = p by omega]; ring
  right := by
    refine Psd_mix4 (s := 1-t) (t := t) (m := (h-1-p:ℕ)*(D - C*(t*(1-t)*(e₂-e₁)^2))) (r := 0) (by linarith) t0 (mul_nonneg (by positivity) (by linarith)) le_rfl
      A.right B.right (Psd_one _) fun x y => ?_
    rw [bonds_mix, lfts_mix, show h-1+1-(p+1) = h-1-p by omega]; ring
  softL := by
    have l3 := A.l3
    have g : Psd (l+1+2) (rgt 6 (Field.sqL fun x y => 1 * A.Λl x y + (-1) * B.Λl x y)) := by
      have := Psd_rgt (Field.Psd_sqL fun x y => 1 * A.Λl x y + (-1) * B.Λl x y) (l-3)
      rwa [show 6+(l-3) = l+1+2 by omega] at this
    refine Psd_mix4 (s := 1-t) (t := t) (m := 2*(D - C*(t*(1-t)*(e₂-e₁)^2))) (r := C*(t*(1-t))) (by linarith) t0 (by linarith) (mul_nonneg hC (mul_nonneg t0 (by linarith)))
      A.softL B.softL g fun x y => ?_
    rw [bonds_mix, lfts_mix, show 2+1-1 = 2 by norm_num]
    have g1 : rgt 6 (Field.linL (fun x y => (1-t) * A.Λl x y + t * B.Λl x y)) x y =
        (1-t) * rgt 6 (Field.linL A.Λl) x y + t * rgt 6 (Field.linL B.Λl) x y := by
      simp only [rgt, Field.linL, lft_mix]; split_ifs <;> ring
    have g2 : rgt 6 (Field.sqL fun x y => (1-t) * A.Λl x y + t * B.Λl x y) x y =
        (1-t) * rgt 6 (Field.sqL A.Λl) x y + t * rgt 6 (Field.sqL B.Λl) x y - t*(1-t) * rgt 6 (Field.sqL fun x y => 1 * A.Λl x y + (-1) * B.Λl x y) x y := by
      simp only [rgt, Field.sqL_mix]; split_ifs <;> ring
    rw [g1, g2]; push_cast; ring
  softR := by
    have l3 := A.l3
    have g : Psd (l+1+4) (lfts (l-1) (Field.sqR fun x y => 1 * A.Λr x y + (-1) * B.Λr x y)) := by
      have := Psd_lfts (Field.Psd_sqR fun x y => 1 * A.Λr x y + (-1) * B.Λr x y) (l-1)
      rwa [show l-1+6 = l+1+4 by omega] at this
    refine Psd_mix4 (s := 1-t) (t := t) (m := 4*(D - C*(t*(1-t)*(e₂-e₁)^2))) (r := C*(t*(1-t))) (by linarith) t0 (by linarith) (mul_nonneg hC (mul_nonneg t0 (by linarith)))
      A.softR B.softR g fun x y => ?_
    rw [bonds_mix, rgt_mix, show l+3+1-l = 4 by omega]
    have g1 : lfts (l-1) (Field.linR fun x y => (1-t) * A.Λr x y + t * B.Λr x y) x y = (1-t) * lfts (l-1) (Field.linR A.Λr) x y + t * lfts (l-1) (Field.linR B.Λr) x y := by
      simp only [lfts, Field.linR, Field.lin, rgt, Field.jump]; split_ifs <;> ring
    have g2 : lfts (l-1) (Field.sqR fun x y => (1-t) * A.Λr x y + t * B.Λr x y) x y =
        (1-t) * lfts (l-1) (Field.sqR A.Λr) x y + t * lfts (l-1) (Field.sqR B.Λr) x y - t*(1-t) * lfts (l-1) (Field.sqR fun x y => 1 * A.Λr x y + (-1) * B.Λr x y) x y := by
      simp only [lfts, Field.sqR_mix]; split_ifs <;> ring
    rw [g1, g2]; push_cast; ring

variable {e : ℝ}

end
end Theory.KitaevCut.Window
