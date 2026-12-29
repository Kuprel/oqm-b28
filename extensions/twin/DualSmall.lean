import DualRead

/-! Lift the compressed matrix tests to full windows. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset _root_.Theory.KitaevCut.Window.Dual
noncomputable section

def partialChannel (NN V : Mat) (e dν : ℝ) (k : ℕ) : Mat := fun α β =>
  (if k+1 = 9 then dν * Cert.dgM 21 12 13 α β - NN α β else 0) +
  (if k+1 = 10 then tagged (reward e V) α β else 0)

theorem channel_lv {F : Fam 21 (4+1)} (s : Singles F) (NN V : Mat) (e dν : ℝ) (k : ℕ) {x y : ℕ}
    (hx : x < 2^(4+1+k+2)) (hy : y < 2^(4+1+k+2)) :
    channel (F.LV NN 8) V 12 9 e dν (k+1) x y = F.LV (partialChannel NN V e dν k) k x y := by
  by_cases c : k = 8
  · subst k
    have e1 := Cert.LV_dgM F (z := 12) (a := 13) (r := 12) (by decide) (by decide) (by decide)
      (k := 8) rfl (s 0 (by decide) 8) (s 1 (by decide) 8) hx hy
    have p : partialChannel NN V e dν 8 = fun α β => dν * Cert.dgM 21 12 13 α β - NN α β := by
      funext α β; simp [partialChannel]
    rw [p, channel, atLevel, atLevel, ite_eq_left (by decide), ite_eq_right (by decide), add_zero, ← e1]
    simp only [Fam.LV, rd, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  by_cases d : k = 9
  · subst k
    have p : partialChannel NN V e dν 9 = tagged (reward e V) := by
      funext α β; simp [partialChannel]
    rw [p, channel, atLevel, atLevel, ite_eq_right (by decide), ite_eq_left (by decide), zero_add]
    exact (read_tagged s (reward e V) hx hy).symm
  · have p : partialChannel NN V e dν k = fun _ _ => 0 := by
      funext α β; rw [partialChannel, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    rw [p, channel, atLevel, atLevel, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [add_zero, Fam.LV, rd, zero_mul, sum_const_zero]

structure DualSmall (F : Fam 21 (4+1)) (K : ℕ) (e C νq dν c0 c1 c2 : ℝ) (V : Mat) where
  marks : Singles F
  (S SL SR Λl Λr NN : Mat)
  (P R CL CR : ℕ → Mat)
  hk : 10 ≤ K
  tch : ∀ x < 2^(4+1+(9-1)+2), ∀ y < 2^(4+1+(9-1)+2), touch (1+e) 12 x y ≤ F.LV NN (9-1) x y
  bot : Psd (4+1+1) fun x y => C * bond (1+e) (2+1) x y + νq * one x y + lft S x y - rgt (4+1) S x y - F.PL (P 0) 0 x y - F.QR (R 0) 0 x y
  lev : ∀ k < K, Pos (4*21) fun α β => partialChannel NN V e dν k α β +
    F.lvl K k 1 0 0 (P k) (P k) (R k) (P (k+1)) (R (k+1)) 12 α β
  levL : ∀ k < K, Pos (2*21) (F.lvL K k (CL k) (R k) (CL (k+1)))
  levR : ∀ k < K, Pos (2*21) (F.lvR K k (CR k) (P k) (CR (k+1)))
  sl : Field.Twist Λl
  sr : Field.Skew (2^5) Λr
  left : Psd (4+1) fun x y => C * ∑ i ∈ Icc 1 2, bond (1+e) i x y + S x y + rgt (3+1) SL x y + c0 * one x y - F.CF (CL 0) 0 x y
  right : Psd (4+1) fun x y => (C * ∑ i ∈ Icc (2+1) (4-1), bond (1+e) i x y - lfts 1 SR x y) - S x y - F.CF (CR 0) 0 x y
  softL : Psd (3+1+2) fun x y => C * ∑ i ∈ Icc 1 2, bond (1+e) i x y + c1 * one x y +
    C * (2 * rgt 6 (Field.linL Λl) x y - rgt 6 (Field.sqL Λl) x y) - lfts 2 SL x y
  softR : Psd (3+1+4) fun x y => C * ∑ i ∈ Icc 3 (3+3), bond (1+e) i x y + (c2-C) * one x y +
    C * (lfts (3-1) (Field.linR Λr) x y - lfts (3-1) (Field.sqR Λr) x y) + rgt (3+1) SR x y

def DualSmall.cert {K : ℕ} {F : Fam 21 (4+1)} {e C νq dν c0 c1 c2 : ℝ} {V : Mat}
    (N : DualSmall F K e C νq dν c0 c1 c2 V) :
    DualCert 3 1 4 K 9 12 2 e C νq dν c0 c1 c2 V where
  S := N.S
  SL := N.SL
  SR := N.SR
  Λl := N.Λl
  Λr := N.Λr
  P k := cut0 K k (F.PL (N.P k) k)
  R k := cut0 K k (F.QR (N.R k) k)
  CL k := cut0 K k (F.CF (N.CL k) k)
  CR k := cut0 K k (F.CF (N.CR k) k)
  hl := rfl
  l3 := le_rfl
  wid := rfl
  hp := by decide
  hk := ⟨by decide, N.hk⟩
  P0 := cut0_K _ _
  R0 := cut0_K _ _
  L0 := cut0_K _ _
  C0 := cut0_K _ _
  bot := by
    have := N.hk
    rw [cut0_lt (by omega), cut0_lt (by omega)]; exact N.bot
  T := F.LV N.NN 8
  tch := N.tch
  lev k hk := by
    rw [cut0_lt hk, cut0_lt hk]
    refine Psd_congr (fun x hx y hy => ?_) (F.lvl_add (N.lev k hk))
    rw [channel_lv N.marks _ _ _ _ k hx hy]
  levL k hk := by rw [cut0_lt hk, cut0_lt hk]; exact F.lvL_psd (N.levL k hk)
  levR k hk := by rw [cut0_lt hk, cut0_lt hk]; exact F.lvR_psd (N.levR k hk)
  sl := N.sl
  sr := N.sr
  left := by
    have := N.hk
    rw [cut0_lt (by omega)]; exact N.left
  right := by
    have := N.hk
    rw [cut0_lt (by omega)]; exact N.right
  softL := N.softL
  softR := N.softR

end
end Theory.KitaevCut.Window
