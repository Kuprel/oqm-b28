import SweepSum
import Kitaev.Cut.Hard

/-! The right end of the short chain. -/
set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section
variable {a b : ℕ}
structure EndHard {h K kc a b : ℕ} {e E d0 c : ℝ} {dr : ℕ → ℝ} (C : EndRamp h K kc a b e E d0 c dr) (c' : ℝ) where
  X : ℕ → Mat
  X0 : X K = fun _ _ => 0
  right : Psd (h+1) fun x y => c' * one x y + last (1+e) h x y - C.S 0 x y - X 0 x y
  lev : ∀ k < K, Psd (h+1+k+1) fun x y => lft (X k) x y + C.P 0 k x y - X (k+1) x y
  short : ∀ k < K, Psd (h+1+k) fun x y => C.CL k x y + X k x y

/-- **Hard right end**, for every chain with at least `h+1` sites. -/
theorem EndHard.low {h K kc : ℕ} {e E d0 c c' : ℝ} {dr : ℕ → ℝ} {C : EndRamp h K kc a b e E d0 c dr} (X : EndHard C c')
    (h2 : 2 ≤ h) {n : ℕ} (hn : h+1 ≤ n) (φ : ℕ → ℝ) :
    ∑ x ∈ range (2^n), (-c' - d0*(n-(h+1))) * φ x^2 ≤ En (1+e) n φ := by
  set N2 := ∑ x ∈ range (2^n), φ x^2 with hN2
  have sw := sweep (n := n) (nb := h+1) (K := K) (m₁ := n-(h+1)) (o := 0) (by omega)
    (S := fun _ => C.S 0) (H := fun _ => bond (1+e) h) (X := fun _ x y => d0 * one x y)
    (P := fun _ => C.P 0) (R := fun _ => C.R 0) (Z := fun _ _ _ _ => 0)
    (CL := C.CL) (CR := X.X) (D := fun x y => c' * one x y + last (1+e) h x y) (start := N2 + ∑ k ∈ range h, hh (1+e) n k φ)
    (by
      rcases Nat.lt_or_ge (n-(h+1)) K with q | q
      · exact Or.inr ⟨q, X.short _ q⟩
      · exact Or.inl q) φ (fun _ => C.P0 0) (fun _ => C.R0 0) C.L0 X.X0 (fun _ _ _ => C.flatB)
    (fun _ _ _ k hk => Psd_congr' (C.flatL k hk) fun x y => by ring)
    (by
      have l := Q_nonneg (n := n) (lo := 0) (φ := φ) C.left
      rw [Q_sub (M := fun x y => (1+e^2) * one x y - 2*e * (if y = x ^^^ 3 then 1 else 0) + ∑ i ∈ Icc 1 (h-1), bond (1+e) i x y + C.S 0 x y),
        Q_add (M := fun x y => (1+e^2) * one x y - 2*e * (if y = x ^^^ 3 then 1 else 0) + ∑ i ∈ Icc 1 (h-1), bond (1+e) i x y), left_end h2 (by omega)] at l
      linarith)
    C.levL X.right X.lev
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

end
end Theory.KitaevCut.Window
