import FieldRaw
import Kitaev.Cut.Pad

/-! Interpolating the two end operators. The Gram terms give a positive
correction with coefficient t(1-t) at both ends. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

theorem Field.Psd_sqL (Λ : Mat) : Psd 6 (Field.sqL Λ) := fun f => by
  have e : ∑ x ∈ range (2^6), ∑ y ∈ range (2^6), Field.sqL Λ x y * (f x * f y) = ∑ z ∈ range (2^6), (∑ x ∈ range (2^6), lft Λ z x * f x)^2 := by
    simp only [pow_two, sum_mul_sum]
    simp only [Field.sqL, sum_mul]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e]; exact sum_nonneg fun _ _ => sq_nonneg _

theorem Field.sqL_mix (A B : Mat) (t : ℝ) (x y : ℕ) : Field.sqL (fun x y => (1-t) * A x y + t * B x y) x y =
    (1-t) * Field.sqL A x y + t * Field.sqL B x y - t*(1-t) * Field.sqL (fun x y => 1 * A x y + (-1) * B x y) x y := by
  simp only [Field.sqL, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by simp only [lft_mix]; ring

theorem Field.Psd_sqR (Λ : Mat) : Psd 6 (Field.sqR Λ) := fun f => by
  have e : ∑ x ∈ range (2^6), ∑ y ∈ range (2^6), Field.sqR Λ x y * (f x * f y) = ∑ z ∈ range (2^6), (∑ x ∈ range (2^6), (rgt 5) Λ z x * f x)^2 := by
    simp only [pow_two, sum_mul_sum]
    simp only [Field.sqR, Field.sq, sum_mul]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e]; exact sum_nonneg fun _ _ => sq_nonneg _

theorem Field.sqR_mix (A B : Mat) (t : ℝ) (x y : ℕ) : Field.sqR (fun x y => (1-t) * A x y + t * B x y) x y =
    (1-t) * Field.sqR A x y + t * Field.sqR B x y - t*(1-t) * Field.sqR (fun x y => 1 * A x y + (-1) * B x y) x y := by
  simp only [Field.sqR, Field.sq, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by simp only [rgt_mix]; ring

variable {l q h K kr r p : ℕ} {e₁ e₂ C n₁ n₂ m₁ m₂ : ℝ} {c₁ c₂ : Fin 3 → ℝ}

/-- **Averaging two noise certificates.** -/
def FieldCert.mix (A : FieldCert l q h K kr r p e₁ C n₁ m₁ (c₁ 0) (c₁ 1) (c₁ 2)) (B : FieldCert l q h K kr r p e₂ C n₂ m₂ (c₂ 0) (c₂ 1) (c₂ 2))
    {t D : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (hC : 0 ≤ C) (hD : C*(t*(1-t)*(e₂-e₁)^2) ≤ D) :
    FieldCert l q h K kr r p ((1-t)*e₁+t*e₂) C ((1-t)*n₁+t*n₂+D) ((1-t)*m₁+t*m₂)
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
    rw [touch_mix]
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

def FieldCert.pad {l q kr r p : ℕ} {C νq dν c0 c1 c2 : ℝ} (N : FieldCert l q h K kr r p e C νq dν c0 c1 c2) {K' : ℕ} (hK : K ≤ K') :
    FieldCert l q h K' kr r p e C νq dν c0 c1 c2 where
  S := N.S
  P := upto K N.P
  R := upto K N.R
  CL := upto K N.CL
  CR := upto K N.CR
  SL := N.SL
  SR := N.SR
  Λl := N.Λl
  Λr := N.Λr
  hl := N.hl
  l3 := N.l3
  wid := N.wid
  hp := N.hp
  hk := ⟨N.hk.1, N.hk.2.trans hK⟩
  P0 := upto_ge N.P0 hK
  R0 := upto_ge N.R0 hK
  L0 := upto_ge N.L0 hK
  C0 := upto_ge N.C0 hK
  bot := by rw [upto_le _ (Nat.zero_le _), upto_le _ (Nat.zero_le _)]; exact N.bot
  T := N.T
  tch := N.tch
  lev k _ := by
    have := N.hk
    rcases Nat.lt_or_ge k K with i | i
    · rw [upto_le _ i.le, upto_le _ i.le, upto_le _ i, upto_le _ i]; exact N.lev k i
    · have j : K ≤ k+1 := by omega
      rw [upto_ge N.P0 i, upto_ge N.R0 i, upto_ge N.P0 j, upto_ge N.R0 j]
      exact Psd_zero fun x y => by rw [rgt_zero, lft_zero, ite_eq_right (by omega)]; ring
  levL k _ := by
    rcases Nat.lt_or_ge k K with i | i
    · rw [upto_le _ i.le, upto_le _ i.le, upto_le _ i]; exact N.levL k i
    · rw [upto_ge N.L0 i, upto_ge N.R0 i, upto_ge N.L0 (by omega : K ≤ k+1)]
      exact Psd_zero fun x y => by rw [rgt_zero]; ring
  levR k _ := by
    rcases Nat.lt_or_ge k K with i | i
    · rw [upto_le _ i.le, upto_le _ i.le, upto_le _ i]; exact N.levR k i
    · rw [upto_ge N.C0 i, upto_ge N.P0 i, upto_ge N.C0 (by omega : K ≤ k+1)]
      exact Psd_zero fun x y => by rw [lft_zero]; ring
  sl := N.sl
  sr := N.sr
  left := by rw [upto_le _ (Nat.zero_le _)]; exact N.left
  right := by rw [upto_le _ (Nat.zero_le _)]; exact N.right
  softL := N.softL
  softR := N.softR

end
end Theory.KitaevCut.Window
