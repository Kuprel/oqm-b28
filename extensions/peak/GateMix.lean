import Kitaev.Cut.MixN
import GateNoise

set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

theorem gateTouch_mix {a b t : ℝ} (ha : 0 < gateScale a) (hb : 0 < gateScale b)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (r x y : ℕ) :
    gateTouch ((1-t)*a+t*b) r x y = (1-t)*gateTouch a r x y + t*gateTouch b r x y := by
  have hm : 0 < gateScale ((1-t)*a+t*b) := by
    rw [show gateScale ((1-t)*a+t*b) = (1-t)*gateScale a + t*gateScale b by unfold gateScale; ring]
    rcases t0.eq_or_lt with h|h
    · rw [← h]; simpa
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ha.le) (mul_pos h hb)
  have f (e : ℝ) (he : 0 < gateScale e) (j : ℕ) :
      gateScale e*(gateWeight e-sgnb x j) = gateScale e*(1-sgnb x j) + e := by
    unfold gateWeight
    field_simp
    ring
  simp only [gateTouch, touch, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by
    split_ifs
    · rw [← mul_assoc (gateScale _), ← mul_assoc (gateScale a), ← mul_assoc (gateScale b),
        f _ hm, f _ ha, f _ hb]
      unfold gateScale
      ring
    · ring

variable {l q h K kr r p : ℕ} {e₁ e₂ C n₁ n₂ m₁ m₂ : ℝ} {c₁ c₂ : Fin 3 → ℝ}

/-- **Averaging two noise certificates.** -/
def GateCert.mix (A : GateCert l q h K kr r p e₁ C n₁ m₁ (c₁ 0) (c₁ 1) (c₁ 2)) (B : GateCert l q h K kr r p e₂ C n₂ m₂ (c₂ 0) (c₂ 1) (c₂ 2))
    {t D : ℝ} (ha : 0 < gateScale e₁) (hb : 0 < gateScale e₂) (t0 : 0 ≤ t) (t1 : t ≤ 1) (hC : 0 ≤ C) (hD : C*(t*(1-t)*(e₂-e₁)^2) ≤ D) :
    GateCert l q h K kr r p ((1-t)*e₁+t*e₂) C ((1-t)*n₁+t*n₂+D) ((1-t)*m₁+t*m₂)
      ((1-t)*c₁ 0+t*c₂ 0+(h-1:ℕ)*D) ((1-t)*c₁ 1+t*c₂ 1+2*D) ((1-t)*c₁ 2+t*c₂ 2+4*D) where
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
    rw [gateTouch_mix ha hb t0 t1]
    exact add_le_add (mul_le_mul_of_nonneg_left (A.tch x hx y hy) (by linarith)) (mul_le_mul_of_nonneg_left (B.tch x hx y hy) t0)
  lev k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.lev k hk) (B.lev k hk) fun x y => ?_
    rw [rgt_mix, lft_mix]; split_ifs <;> ring
  levL k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.levL k hk) (B.levL k hk) fun x y => ?_
    rw [rgt_mix]; ring
  levR k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.levR k hk) (B.levR k hk) fun x y => ?_
    rw [lft_mix]; ring
  sl i hi j hj := by rw [A.sl i hi j hj, B.sl i hi j hj]
  sr i hi j hj := by rw [A.sr i hi j hj, B.sr i hi j hj]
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
    have g : Psd (l+1+2) (rgt 4 (Gl fun x y => 1 * A.Λl x y + (-1) * B.Λl x y)) := by
      have := Psd_rgt (Psd_Gl fun x y => 1 * A.Λl x y + (-1) * B.Λl x y) (l-1)
      rwa [show 4+(l-1) = l+1+2 by omega] at this
    refine Psd_mix4 (s := 1-t) (t := t) (m := 2*(D - C*(t*(1-t)*(e₂-e₁)^2))) (r := C*(t*(1-t))) (by linarith) t0 (by linarith) (mul_nonneg hC (mul_nonneg t0 (by linarith)))
      A.softL B.softL g fun x y => ?_
    rw [bonds_mix, lfts_mix, show 2+1-1 = 2 by norm_num]
    have g1 : rgt 4 (fun x y => sgnb x 0 * Lw (fun x y => (1-t) * A.Λl x y + t * B.Λl x y) x y) x y =
        (1-t) * rgt 4 (fun x y => sgnb x 0 * Lw A.Λl x y) x y + t * rgt 4 (fun x y => sgnb x 0 * Lw B.Λl x y) x y := by
      simp only [rgt, Lw_mix]; split_ifs <;> ring
    have g2 : rgt 4 (Gl fun x y => (1-t) * A.Λl x y + t * B.Λl x y) x y =
        (1-t) * rgt 4 (Gl A.Λl) x y + t * rgt 4 (Gl B.Λl) x y - t*(1-t) * rgt 4 (Gl fun x y => 1 * A.Λl x y + (-1) * B.Λl x y) x y := by
      simp only [rgt, Gl_mix]; split_ifs <;> ring
    show C * _ + _ + C * (2 * _ - rgt 4 (Gl fun x y => (1-t) * A.Λl x y + t * B.Λl x y) x y) - _ = (1-t) * (C * _ + _ + C * (2 * _ - rgt 4 (Gl A.Λl) x y) - _) +
      t * (C * _ + _ + C * (2 * _ - rgt 4 (Gl B.Λl) x y) - _) + _ + _
    rw [g1, g2]; push_cast; ring
  softR := by
    have g : Psd (l+1+4) (lfts l (L2 3 fun x y => 1 * A.Λr x y + (-1) * B.Λr x y)) := by
      have := Psd_lfts (Psd_L2 3 fun x y => 1 * A.Λr x y + (-1) * B.Λr x y) l
      rwa [show l+(3+2) = l+1+4 by omega] at this
    refine Psd_mix4 (s := 1-t) (t := t) (m := 4*(D - C*(t*(1-t)*(e₂-e₁)^2))) (r := C*(t*(1-t))) (by linarith) t0 (by linarith) (mul_nonneg hC (mul_nonneg t0 (by linarith)))
      A.softR B.softR g fun x y => ?_
    rw [bonds_mix, rgt_mix, show l+3+1-l = 4 by omega]
    have g1 : lfts l (LJ 3 fun x y => (1-t) * A.Λr x y + t * B.Λr x y) x y = (1-t) * lfts l (LJ 3 A.Λr) x y + t * lfts l (LJ 3 B.Λr) x y := by
      simp only [lfts, LJ, rgt_mix]; split_ifs <;> ring
    have g2 : lfts l (L2 3 fun x y => (1-t) * A.Λr x y + t * B.Λr x y) x y =
        (1-t) * lfts l (L2 3 A.Λr) x y + t * lfts l (L2 3 B.Λr) x y - t*(1-t) * lfts l (L2 3 fun x y => 1 * A.Λr x y + (-1) * B.Λr x y) x y := by
      simp only [lfts, L2_mix]; split_ifs <;> ring
    rw [g1, g2]; push_cast; ring

end
end Theory.KitaevCut.Window

