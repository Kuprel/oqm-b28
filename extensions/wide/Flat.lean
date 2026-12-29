import Kitaev.Cut.RawW

/-! A certificate for a finite chain with its physical ends.
The overlap inequalities on long words use the same lifting and summation
lemmas as the ramp argument. Only the constant coefficient is needed here. -/

set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section
variable {h K d : ℕ} {e d0 c' : ℝ}

structure Flat (h K : ℕ) (e d0 c' : ℝ) where
  S : Mat
  (P R CL X : ℕ → Mat)
  P0 : P K = fun _ _ => 0
  R0 : R K = fun _ _ => 0
  L0 : CL K = fun _ _ => 0
  X0 : X K = fun _ _ => 0
  flatB : Psd (h+2) fun x y => bond (1+e) h x y + d0 * one x y + lft S x y - rgt (h+1) S x y - P 0 x y - R 0 x y
  flatL : ∀ k < K, Psd (h+1+k+2) fun x y => rgt (h+1+k+1) (P k) x y + lft (R k) x y - P (k+1) x y - R (k+1) x y
  left : Psd (h+1) fun x y => (1+e^2) * one x y - 2*e * (if y = x ^^^ 3 then 1 else 0) +
    ∑ i ∈ Icc 1 (h-1), bond (1+e) i x y + S x y - CL 0 x y
  levL : ∀ k < K, Psd (h+1+k+1) fun x y => rgt (h+1+k) (CL k) x y + R k x y - CL (k+1) x y
  right : Psd (h+1) fun x y => c' * one x y + last (1+e) h x y - S x y - X 0 x y
  lev : ∀ k < K, Psd (h+1+k+1) fun x y => lft (X k) x y + P k x y - X (k+1) x y
  short : ∀ k < K, Psd (h+1+k) fun x y => CL k x y + X k x y

/-- Sum the overlapping matrix inequalities to get the energy estimate. -/
theorem Flat.low (C : Flat h K e d0 c')
    (h2 : 2 ≤ h) {n : ℕ} (hn : h+1 ≤ n) (φ : ℕ → ℝ) :
    ∑ x ∈ range (2^n), (-c' - d0*(n-(h+1))) * φ x^2 ≤ En (1+e) n φ := by
  set N2 := ∑ x ∈ range (2^n), φ x^2 with hN2
  have sw := sweep (n := n) (nb := h+1) (K := K) (m₁ := n-(h+1)) (o := 0) (by omega)
    (S := fun _ => C.S) (H := fun _ => bond (1+e) h) (X := fun _ x y => d0 * one x y)
    (P := fun _ => C.P) (R := fun _ => C.R) (Z := fun _ _ _ _ => 0)
    (CL := C.CL) (CR := C.X) (D := fun x y => c' * one x y + last (1+e) h x y) (start := N2 + ∑ k ∈ range h, hh (1+e) n k φ)
    (by
      rcases Nat.lt_or_ge (n-(h+1)) K with q | q
      · exact Or.inr ⟨q, C.short _ q⟩
      · exact Or.inl q) φ (fun _ => C.P0) (fun _ => C.R0) C.L0 C.X0 (fun _ _ _ => C.flatB)
    (fun _ _ _ k hk => Psd_congr' (C.flatL k hk) fun x y => by ring)
    (by
      have l := Q_nonneg (n := n) (lo := 0) (φ := φ) C.left
      rw [Q_sub (M := fun x y => (1+e^2) * one x y - 2*e * (if y = x ^^^ 3 then 1 else 0) + ∑ i ∈ Icc 1 (h-1), bond (1+e) i x y + C.S x y),
        Q_add (M := fun x y => (1+e^2) * one x y - 2*e * (if y = x ^^^ 3 then 1 else 0) + ∑ i ∈ Icc 1 (h-1), bond (1+e) i x y), left_end h2 (by omega)] at l
      linarith)
    C.levL C.right C.lev
  rw [Q_add (M := fun x y => c' * one x y), Q_smul, Q_one (by omega), ← hN2, zero_add, Q_last (by omega) (by omega)] at sw
  have f : ∑ m ∈ Icc 1 (n-(h+1)), (Q n (0+m-1) (h+1+1) (bond (1+e) h) φ + Q n (0+m-1) (h+1+1) (fun x y => d0 * one x y) φ +
      ∑ k ∈ range (min K (m-1)), Q n (0+m-2-k) (h+1+k+2) (fun _ _ => 0) φ) =
      ∑ i ∈ range (n-(h+1)), hh (1+e) n (h+i) φ + ((n:ℝ)-(h+1))*(d0*N2) := by
    rw [RampCert.sum_Icc_range, show ((n:ℝ)-(h+1))*(d0*N2) = ∑ i ∈ range (n-(h+1)), d0*N2 by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hn]; push_cast; ring, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [Q_smul, Q_one (by omega), sum_eq_zero fun k _ => Q_zero, add_zero, Q_bond (1+e) (by omega) (by omega) (by omega),
      ← hh_eq (by omega) (by omega), show 0+(i+1)-1+h = h+i by omega]
  rw [f] at sw
  have g : En (1+e) n φ = N2 + ∑ k ∈ range h, hh (1+e) n k φ + ∑ i ∈ range (n-(h+1)), hh (1+e) n (h+i) φ + (hh (1+e) n (n-1) φ + hh (1+e) n n φ) := by
    rw [En, ← hN2, sum_range_succ, show n = (h+(n-(h+1)))+1 by omega, sum_range_succ, sum_range_add]
    rw [show h+(n-(h+1))+1 = n by omega, show h+(n-(h+1)) = n-1 by omega]; ring
  rw [← mul_sum, ← hN2, g]
  linarith


/-- Compress all the longer windows using a family of word maps. -/
structure Packed (F : Fam d (h+1)) (K : ℕ) (e d0 c' : ℝ) where
  z : ℕ
  hz : z < d
  S : Mat
  (P R CL X : ℕ → Mat)
  hK : 0 < K
  b0 : ∀ w < 2^(h+1), F.V 0 z w = if w = 0 then 1 else 0
  hR : ∀ t < 2, ∀ o < d, F.R z t o = if t = 0 ∧ o = z then 1 else 0
  flatB : Psd (h+2) fun x y => bond (1+e) h x y + d0 * one x y + lft S x y - rgt (h+1) S x y - F.PL (P 0) 0 x y - F.QR (R 0) 0 x y
  flatL : ∀ k < K, Pos (4*d) (F.lvl K k 1 0 0 (P k) (P k) (R k) (P (k+1)) (R (k+1)) z)
  left : Psd (h+1) fun x y => (1+e^2) * one x y - 2*e * (if y = x ^^^ 3 then 1 else 0) +
    ∑ i ∈ Icc 1 (h-1), bond (1+e) i x y + S x y - F.CF (CL 0) 0 x y
  levL : ∀ k < K, Pos (2*d) (F.lvL K k (CL k) (R k) (CL (k+1)))
  hard : Psd (h+1) fun x y => c' * one x y + last (1+e) h x y - S x y - F.CF (X 0) 0 x y
  levX : ∀ k < K, Pos (2*d) (F.lvR K k (X k) (P k) (X (k+1)))
  short : ∀ k < K, Pos d fun i j => CL k i j + X k i j


def Packed.unfold {F : Fam d (h+1)} (C : Packed F K e d0 c') : Flat h K e d0 c' where
  S := C.S
  P k := cut0 K k (F.PL (C.P k) k)
  R k := cut0 K k (F.QR (C.R k) k)
  CL k := cut0 K k (F.CF (C.CL k) k)
  X k := cut0 K k (F.CF (C.X k) k)
  P0 := cut0_K _ _
  R0 := cut0_K _ _
  L0 := cut0_K _ _
  X0 := cut0_K _ _
  flatB := by rw [cut0_lt C.hK, cut0_lt C.hK]; exact C.flatB
  flatL k hk := by
    rw [cut0_lt hk, cut0_lt hk]
    refine Psd_congr' (F.lvl_psd C.hz (F.zero_vec C.hz C.b0 C.hR k) (C.flatL k hk)) fun x y => ?_
    ring
  left := by rw [cut0_lt C.hK]; exact C.left
  levL k hk := by rw [cut0_lt hk, cut0_lt hk]; exact F.lvL_psd (C.levL k hk)
  right := by rw [cut0_lt C.hK]; exact C.hard
  lev k hk := by rw [cut0_lt hk, cut0_lt hk]; exact F.lvR_psd (C.levX k hk)
  short k hk := by rw [cut0_lt hk, cut0_lt hk]; exact F.CF_psd (C.short k hk)

end
end Theory.KitaevCut.Window
