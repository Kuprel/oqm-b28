import FieldLeftWin
import FieldRightWin
import DualCharge

/-! A second level of windows supplies the quadratic correction at a cut. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Theory.KitaevCut.Window
open Finset _root_.Theory.KitaevCut.Window.Dual
noncomputable section

structure DualCert (l q h K kr r p : ℕ) (e C νq dν c0 c1 c2 : ℝ) (V : Mat) where
  S : Mat
  P : ℕ → Mat
  R : ℕ → Mat
  CL : ℕ → Mat
  CR : ℕ → Mat
  SL : Mat
  SR : Mat
  Λl : Mat
  Λr : Mat
  hl : h = l+q
  l3 : 3 ≤ l
  wid : h+kr = r+1
  hp : p+1 ≤ h
  hk : 1 ≤ kr ∧ kr+1 ≤ K
  P0 : P K = fun _ _ => 0
  R0 : R K = fun _ _ => 0
  L0 : CL K = fun _ _ => 0
  C0 : CR K = fun _ _ => 0
  bot : Psd (h+1+1) fun x y => C * bond (1+e) (p+1) x y + νq * one x y + lft S x y - rgt (h+1) S x y - P 0 x y - R 0 x y
  /-- `T` majorises the change of a run. -/
  T : Mat
  tch : ∀ x < 2^(r+3), ∀ y < 2^(r+3), touch (1+e) r x y ≤ T x y
  lev : ∀ k < K, Psd (h+1+k+2) fun x y => channel T V r kr e dν (k+1) x y +
    rgt (h+1+k+1) (P k) x y + lft (R k) x y - P (k+1) x y - R (k+1) x y
  levL : ∀ k < K, Psd (h+1+k+1) fun x y => rgt (h+1+k) (CL k) x y + R k x y - CL (k+1) x y
  levR : ∀ k < K, Psd (h+1+k+1) fun x y => lft (CR k) x y + P k x y - CR (k+1) x y
  sl : Field.Twist Λl
  sr : Field.Skew (2^5) Λr
  left : Psd (h+1) fun x y => C * ∑ i ∈ Icc 1 p, bond (1+e) i x y + S x y + rgt (l+1) SL x y + c0 * one x y - CL 0 x y
  right : Psd (h+1) fun x y => (C * ∑ i ∈ Icc (p+1) (h-1), bond (1+e) i x y - lfts q SR x y) - S x y - CR 0 x y
  softL : Psd (l+1+2) fun x y => C * ∑ i ∈ Icc 1 2, bond (1+e) i x y + c1 * one x y +
    C * (2 * rgt 6 (Field.linL Λl) x y - rgt 6 (Field.sqL Λl) x y) - lfts 2 SL x y
  softR : Psd (l+1+4) fun x y => C * ∑ i ∈ Icc l (l+3), bond (1+e) i x y + (c2-C) * one x y +
    C * (lfts (l-1) (Field.linR Λr) x y - lfts (l-1) (Field.sqR Λr) x y) + rgt (l+1) SR x y

theorem DualCert.billed_low {l q h K kr r p : ℕ} {e C νq dν c0 c1 c2 : ℝ} {V : Mat} (N : DualCert l q h K kr r p e C νq dν c0 c1 c2 V)
    (hd : 0 ≤ dν) (he : 0 < e) (hC : 0 ≤ C) {n s nr : ℕ}
    (hs : 5 ≤ s) (hK : K ≤ kr+1+nr) (hn : s+nr+r+4 ≤ n) {φ : ℕ → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    ∑ j ∈ range nr, Dual.bill e V n (s-3+j) r φ ≤ C * En (1+e) n φ +
      (c0 + c1 + c2 + νq*(kr+1+nr)+dν) * ∑ x ∈ range (2^n), φ x^2 + dν * ∑ j ∈ range nr, ∑ x ∈ range (2^n), emp (s+j) r x * φ x^2 := by
  have w := N.wid
  have hp := N.hp
  have hl := N.hl
  have l3 := N.l3
  obtain ⟨k1, k2⟩ := N.hk
  set N2 := ∑ x ∈ range (2^n), φ x^2 with hN2
  set o := s-3 with ho
  -- left end
  have l1 := Q_nonneg (n := n) (lo := o-2) (φ := φ) N.softL
  rw [Q_sub (M' := lfts 2 N.SL), Q_add (M' := fun x y =>
      C * (2 * rgt 6 (Field.linL N.Λl) x y - rgt 6 (Field.sqL N.Λl) x y)), Q_add (M' := fun x y => c1 * one x y),
    Q_smul, Q_smul, Q_smul, Q_sub (M := fun x y => 2 * rgt 6 (Field.linL N.Λl) x y), Q_smul, Q_one (by omega),
    Q_lfts 2 _ (by omega), ← hN2, Q_Icc (1+e) φ (by omega) (by omega) (by omega) (by omega),
    show l+1+2 = 6+(l-3) by omega, Q_rgts (l-3) (by omega), Q_rgts (l-3) (by omega)] at l1
  have l2 := Field.left_win (g := 1+e) (n := n) (c := o-2) (by omega) N.sl φ
  have l3' := Q_nonneg (n := n) (lo := o) (φ := φ) N.left
  have l4 : Q n o (h+1) (rgt (l+1) N.SL) φ = Q n o (l+1) N.SL φ := by rw [show h+1 = l+1+q by omega, Q_rgts q (by omega)]
  rw [Q_sub (M' := N.CL 0), Q_add (M' := fun x y => c0 * one x y), Q_add (M' := rgt (l+1) N.SL), Q_add (M' := N.S), Q_smul, Q_smul, Q_one (by omega),
    Q_Icc (1+e) φ (by omega) (by omega) (by omega) (by omega), Nat.add_sub_cancel, l4, ← hN2] at l3'
  rw [show o-2+2 = o by omega, show 2+1-1 = 2 by norm_num] at l1
  -- right end
  set m₁ := kr+1+nr with hm
  have r1 := Q_nonneg (n := n) (lo := o+m₁+q) (φ := φ) N.softR
  rw [Q_add (M' := rgt (l+1) N.SR), Q_add (M' := fun x y =>
      C * (lfts (l-1) (Field.linR N.Λr) x y - lfts (l-1) (Field.sqR N.Λr) x y)),
    Q_add (M' := fun x y => (c2-C) * one x y), Q_smul, Q_smul, Q_smul, Q_sub (M := lfts (l-1) (Field.linR N.Λr)), Q_one (by omega),
    Q_rgts 4 (by omega), ← hN2, Q_Icc (1+e) φ (by omega) (by omega) (by omega) (by omega), show l+3+1-l = 4 by omega,
    show l+1+4 = 6+(l-1) by omega, Q_lfts (l-1) _ (by omega), Q_lfts (l-1) _ (by omega),
    show o+m₁+q+l = o+m₁+h by omega, show o+m₁+q+(l-1) = o+m₁+h-1 by omega] at r1
  have r2 := Field.right_win he (n := n) (lo := o+m₁+h-1) (by omega) N.sr φ
  rw [show o+m₁+h-1+5 = o+m₁+h+3+1 by omega] at r2
  -- the windows
  have sw := sweep (n := n) (nb := h+1) (K := K) (m₁ := m₁) (o := o) (by omega)
    (S := fun _ => N.S) (H := fun _ x y => C * bond (1+e) (p+1) x y) (X := fun _ x y => νq * one x y)
    (P := fun _ => N.P) (R := fun _ => N.R) (Z := fun _ => channel N.T V r kr e dν)
    (CL := N.CL) (CR := N.CR) (D := fun x y => C * ∑ i ∈ Icc (p+1) (h-1), bond (1+e) i x y - lfts q N.SR x y)
    (start := C * ∑ l ∈ range p, hh (1+e) n (o+1+l) φ + Q n o (l+1) N.SL φ + c0 * N2) (Or.inl hK) φ (fun _ => N.P0) (fun _ => N.R0) N.L0 N.C0
    (fun _ _ _ => N.bot) (fun _ _ _ => N.lev) (by linarith) N.levL N.right N.levR
  have r4 : Q n (o+m₁) (h+1) (lfts q N.SR) φ = Q n (o+m₁+q) (l+1) N.SR φ := by rw [show h+1 = l+1+q by omega, Q_lfts q _ (by omega)]
  rw [Q_sub (M' := lfts q N.SR), Q_smul, Q_Icc (1+e) φ (by omega) (by omega) (by omega) (by omega),
    show h-1+1-(p+1) = h-1-p by omega, r4] at sw
  have wz := payoff (n := n) (o := o) (nr := nr) he hd (by omega) w k1 k2 N.tch V hφ
  rw [← hm, show o+3 = s by omega, ← hN2] at wz
  have w1 : ∑ m ∈ Icc 1 m₁, (Q n (o+m-1) (h+1+1) (fun x y => C * bond (1+e) (p+1) x y) φ +
      Q n (o+m-1) (h+1+1) (fun x y => νq * one x y) φ + levels n o h K (channel N.T V r kr e dν) m φ) ≤
      C * ∑ i ∈ range m₁, hh (1+e) n (o+1+p+i) φ + m₁*(νq*N2) +
      (dν * N2 + (dν * ∑ j ∈ range nr, ∑ x ∈ range (2^n), emp (s+j) r x * φ x^2 -
        ∑ j ∈ range nr, Dual.bill e V n (o+j) r φ)) := by
    rw [sum_add_distrib]
    refine add_le_add (le_of_eq ?_) wz
    rw [sum_Icc_range', mul_sum, ← nsmul_eq_mul, ← card_range m₁, ← sum_const, card_range, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [Q_smul, Q_smul, Q_one (by omega), Q_bond (1+e) (by omega) (by omega) (by omega), ← hh_eq (by omega) (by omega),
      show o+(i+1)-1+(p+1) = o+1+p+i by omega, hN2]
  unfold levels at w1
  -- all bonds up to the right soft end
  have all : ∑ k ∈ range (o+m₁+h+3+1), hh (1+e) n k φ = ∑ k ∈ range (o-2+1), hh (1+e) n k φ + ∑ l ∈ range 2, hh (1+e) n (o-2+1+l) φ +
      ∑ l ∈ range p, hh (1+e) n (o+1+l) φ + ∑ i ∈ range m₁, hh (1+e) n (o+1+p+i) φ + ∑ l ∈ range (h-1-p), hh (1+e) n (o+m₁+(p+1)+l) φ +
      ∑ l ∈ range 4, hh (1+e) n (o+m₁+h+l) φ := by
    have a1 : ∀ t u t', t' = t → ∑ l ∈ range u, hh (1+e) n (t'+l) φ = ∑ k ∈ range (t+u), hh (1+e) n k φ - ∑ k ∈ range t, hh (1+e) n k φ := by
      rintro t u _ rfl; rw [sum_range_add]; ring
    rw [a1 (o-2+1) 2 _ rfl, a1 (o-2+1+2) p _ (by omega), a1 (o-2+1+2+p) m₁ _ (by omega), a1 (o-2+1+2+p+m₁) (h-1-p) _ (by omega),
      a1 (o-2+1+2+p+m₁+(h-1-p)) 4 _ (by omega), show o-2+1+2+p+m₁+(h-1-p)+4 = o+m₁+h+3+1 by omega]
    ring
  rw [all] at r2
  have l2 := mul_le_mul_of_nonneg_left l2 hC
  have r2 := mul_le_mul_of_nonneg_left r2 hC
  have cm : (m₁:ℝ) = kr+1+nr := by rw [hm]; push_cast; rfl
  rw [cm] at w1
  linarith

end
end Theory.KitaevCut.Window
