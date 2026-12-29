import CreditCut
import Kitaev.Cut.Noise

/-! Use the diagonal of the compressed matrix to pay for the extra energy at each cut.
The matrix also includes the compensating 5 times the indicator of an empty run.
This keeps every entry nonnegative, preserving the ordinary noise certificate. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

def surcharge (e : ℝ) (r : ℕ) : Mat := fun x y =>
  if x = y then (5 - credit e 2 x) * full r x else 0

def billed (e : ℝ) (n lo r : ℕ) (φ : ℕ → ℝ) : ℝ :=
  runN (1+e) n lo r φ + ∑ x ∈ range (2^n), (5 - credit e (lo+2) x) * emp (lo+2) r x * φ x^2

theorem credit_win {lo r u x : ℕ} (hu : u < 2^lo) (hx : x < 2^(r+3)) (e : ℝ) (v : ℕ) :
    credit e (lo+2) (u + 2^lo*(x + 2^(r+3)*v)) = credit e 2 x := by
  simp only [credit, sl, show lo+2-1 = lo+1 by omega, Nat.add_sub_cancel, Nat.reduceSub,
    ite_eq_right (show lo+2 ≠ 0 by omega), ite_eq_right (show lo+1 ≠ 0 by omega),
    ite_eq_right (show 2 ≠ 0 by decide), ite_eq_right (show 1 ≠ 0 by decide), sgnb]
  rw [bit_mid hu hx (show 1 < r+3 by omega)]
  have a := bit_mid (v := v) hu hx (show 0 < r+3 by omega)
  simp only [Nat.add_zero] at a
  rw [a]

theorem Q_billed {n lo r : ℕ} {e : ℝ} (hn : lo+(r+3) ≤ n) (φ : ℕ → ℝ) :
    Q n lo (r+3) (fun x y => touch (1+e) r x y + surcharge e r x y) φ = billed e n lo r φ := by
  rw [Q_add, Q_touch hn, billed]
  congr 1
  rw [split3 hn, Q]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => sum_congr rfl fun x hx => ?_
  rw [emp_win (mem_range.1 hu) (mem_range.1 hx), credit_win (mem_range.1 hu) (mem_range.1 hx)]
  simp only [surcharge, ite_mul, zero_mul, sum_ite_eq, ite_eq_left hx]
  ring

/-- Repeat the window sum, keeping the diagonal charge in the comparison at the run level. -/
theorem NoiseCert.billed_low {l q h K kr r p : ℕ} {e C νq dν c0 c1 c2 : ℝ} (N : NoiseCert l q h K kr r p e C νq dν c0 c1 c2) (strong : ∀ x < 2^(r+3), ∀ y < 2^(r+3), touch (1+e) r x y + surcharge e r x y ≤ N.T x y)
    (he : 0 < e) (hC : 0 ≤ C) {n s nr : ℕ}
    (hs : 4 ≤ s) (hK : K ≤ nr+kr) (hn : s+nr+r+4 ≤ n) {φ : ℕ → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    ∑ j ∈ range nr, billed e n (s-2+j) r φ ≤ C * En (1+e) n φ +
      (c0 + c1 + c2 + νq*(nr+kr)) * ∑ x ∈ range (2^n), φ x^2 + dν * ∑ j ∈ range nr, ∑ x ∈ range (2^n), emp (s+j) r x * φ x^2 := by
  have w := N.wid
  have hp := N.hp
  have hl := N.hl
  have l3 := N.l3
  obtain ⟨k1, k2⟩ := N.hk
  set N2 := ∑ x ∈ range (2^n), φ x^2 with hN2
  set o := s-2 with ho
  -- left end
  have l1 := Q_nonneg (n := n) (lo := o-2) (φ := φ) N.softL
  rw [Q_sub (M' := lfts 2 N.SL), Q_add (M' := fun x y => C * (2 * rgt 4 (fun x y => sgnb x 0 * Lw N.Λl x y) x y -
      rgt 4 (fun x y => ∑ z ∈ range (2^4), Lw N.Λl z x * Lw N.Λl z y) x y)), Q_add (M' := fun x y => c1 * one x y),
    Q_smul, Q_smul, Q_smul, Q_sub (M := fun x y => 2 * rgt 4 (fun x y => sgnb x 0 * Lw N.Λl x y) x y), Q_smul, Q_one (by omega),
    Q_lfts 2 _ (by omega), ← hN2, Q_Icc (1+e) φ (by omega) (by omega) (by omega) (by omega),
    show l+1+2 = 4+(l-1) by omega, Q_rgts (l-1) (by omega), Q_rgts (l-1) (by omega)] at l1
  have l2 := soft_win_left (g := 1+e) (n := n) (c := o-2) (by omega) N.sl φ
  have l3' := Q_nonneg (n := n) (lo := o) (φ := φ) N.left
  have l4 : Q n o (h+1) (rgt (l+1) N.SL) φ = Q n o (l+1) N.SL φ := by rw [show h+1 = l+1+q by omega, Q_rgts q (by omega)]
  rw [Q_sub (M' := N.CL 0), Q_add (M' := fun x y => c0 * one x y), Q_add (M' := rgt (l+1) N.SL), Q_add (M' := N.S), Q_smul, Q_smul, Q_one (by omega),
    Q_Icc (1+e) φ (by omega) (by omega) (by omega) (by omega), Nat.add_sub_cancel, l4, ← hN2] at l3'
  rw [show o-2+2 = o by omega, show 2+1-1 = 2 by norm_num] at l1
  -- right end
  set m₁ := nr+kr with hm
  have r1 := Q_nonneg (n := n) (lo := o+m₁+q) (φ := φ) N.softR
  rw [Q_add (M' := rgt (l+1) N.SR), Q_add (M' := fun x y => C * (2 * lfts l (LJ 3 N.Λr) x y - lfts l (L2 3 N.Λr) x y)),
    Q_add (M' := fun x y => (c2-C) * one x y), Q_smul, Q_smul, Q_smul, Q_sub (M := fun x y => 2 * lfts l (LJ 3 N.Λr) x y), Q_smul, Q_one (by omega),
    Q_rgts 4 (by omega), ← hN2, Q_Icc (1+e) φ (by omega) (by omega) (by omega) (by omega), show l+3+1-l = 4 by omega,
    show l+1+4 = (3+2)+l by ring, Q_lfts l _ (by omega), Q_lfts l _ (by omega), show o+m₁+q+l = o+m₁+h by omega] at r1
  have r2 := soft_win he (n := n) (lo := o+m₁+h) (h := 3) (by omega) N.sr φ
  -- the windows
  have sw := sweep (n := n) (nb := h+1) (K := K) (m₁ := m₁) (o := o) (by omega)
    (S := fun _ => N.S) (H := fun _ x y => C * bond (1+e) (p+1) x y) (X := fun _ x y => νq * one x y)
    (P := fun _ => N.P) (R := fun _ => N.R) (Z := fun _ k x y => if k = kr then dν * fullM r x y - N.T x y else 0)
    (CL := N.CL) (CR := N.CR) (D := fun x y => C * ∑ i ∈ Icc (p+1) (h-1), bond (1+e) i x y - lfts q N.SR x y)
    (start := C * ∑ l ∈ range p, hh (1+e) n (o+1+l) φ + Q n o (l+1) N.SL φ + c0 * N2) (Or.inl hK) φ (fun _ => N.P0) (fun _ => N.R0) N.L0 N.C0
    (fun _ _ _ => N.bot) (fun _ _ _ => N.lev) (by linarith) N.levL N.right N.levR
  have r4 : Q n (o+m₁) (h+1) (lfts q N.SR) φ = Q n (o+m₁+q) (l+1) N.SR φ := by rw [show h+1 = l+1+q by omega, Q_lfts q _ (by omega)]
  rw [Q_sub (M' := lfts q N.SR), Q_smul, Q_Icc (1+e) φ (by omega) (by omega) (by omega) (by omega),
    show h-1+1-(p+1) = h-1-p by omega, r4] at sw
  have wz : ∀ m, 1 ≤ m → m ≤ m₁ → ∑ k ∈ range (min K (m-1)), Q n (o+m-2-k) (h+1+k+2) (fun x y => if k+1 = kr then dν * fullM r x y - N.T x y else 0) φ ≤
      if kr < m then dν * ∑ x ∈ range (2^n), emp (o+(m-1-kr)+2) r x * φ x^2 - billed e n (o+(m-1-kr)) r φ else 0 := by
    intro m h1 h2
    split_ifs with c
    · rw [sum_eq_single (kr-1)]
      · rw [show (fun x y => if kr-1+1 = kr then dν * fullM r x y - N.T x y else 0) = fun x y => dν * fullM r x y - N.T x y from
          funext fun x => funext fun y => ite_eq_left (by omega), show h+1+(kr-1)+2 = r+3 by omega, show o+m-2-(kr-1) = o+(m-1-kr) by omega,
          Q_sub (M := fun x y => dν * fullM r x y), Q_smul, Q_fullM (by omega), ← Q_billed (by omega)]
        have := Q_mono (n := n) (lo := o+(m-1-kr)) strong hφ
        linarith
      · intro k _ hk
        rw [show (fun x y => if k+1 = kr then dν * fullM r x y - N.T x y else 0) = fun _ _ => (0:ℝ) from
          funext fun x => funext fun y => ite_eq_right (by omega), Q_zero]
      · intro hm; exact absurd (mem_range.2 (by omega)) hm
    · refine le_of_eq (sum_eq_zero fun k hk => ?_)
      have := mem_range.1 hk
      rw [show (fun x y => if k+1 = kr then dν * fullM r x y - N.T x y else 0) = fun _ _ => (0:ℝ) from
        funext fun x => funext fun y => ite_eq_right (by omega), Q_zero]
  have w1 : ∑ m ∈ Icc 1 m₁, (Q n (o+m-1) (h+1+1) (fun x y => C * bond (1+e) (p+1) x y) φ + Q n (o+m-1) (h+1+1) (fun x y => νq * one x y) φ +
      ∑ k ∈ range (min K (m-1)), Q n (o+m-2-k) (h+1+k+2) (fun x y => if k+1 = kr then dν * fullM r x y - N.T x y else 0) φ) ≤
      ∑ i ∈ range m₁, (C * hh (1+e) n (o+1+p+i) φ + νq * N2 + if kr < i+1 then dν * ∑ x ∈ range (2^n), emp (o+(i+1-1-kr)+2) r x * φ x^2 -
        billed e n (o+(i+1-1-kr)) r φ else 0) := by
    rw [sum_Icc_range']
    refine sum_le_sum fun i hi => ?_
    have hi := mem_range.1 hi
    refine add_le_add (le_of_eq ?_) (wz (i+1) (by omega) (by omega))
    rw [Q_smul, Q_smul, Q_one (by omega), Q_bond (1+e) (by omega) (by omega) (by omega), ← hh_eq (by omega) (by omega),
      show o+(i+1)-1+(p+1) = o+1+p+i by omega]
  have w2 : ∑ i ∈ range m₁, (C * hh (1+e) n (o+1+p+i) φ + νq * N2 + if kr < i+1 then dν * ∑ x ∈ range (2^n), emp (o+(i+1-1-kr)+2) r x * φ x^2 -
        billed e n (o+(i+1-1-kr)) r φ else 0) = C * ∑ i ∈ range m₁, hh (1+e) n (o+1+p+i) φ + m₁*(νq*N2) +
        (dν * ∑ j ∈ range nr, ∑ x ∈ range (2^n), emp (s+j) r x * φ x^2 - ∑ j ∈ range nr, billed e n (o+j) r φ) := by
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    congr 1
    rw [hm, add_comm nr kr, sum_range_add, sum_eq_zero fun i hi => ite_eq_right (by have := mem_range.1 hi; omega), zero_add, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [ite_eq_left (by omega), show o+(kr+j+1-1-kr)+2 = s+j by omega, show o+(kr+j+1-1-kr) = o+j by omega]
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
  rw [w2] at w1
  have cm : (m₁:ℝ) = nr+kr := by rw [hm]; push_cast; rfl
  rw [cm] at w1
  linarith

end
end Theory.KitaevCut.Window
