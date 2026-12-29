import SweepHard
import Kitaev.Cut.Pad

/-! Extend the sequence of matrix inequalities by zeros. -/
set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section
variable {h K kc a b : ℕ} {e E d0 c : ℝ} {dr : ℕ → ℝ}

def EndRamp.pad (C : EndRamp h K kc a b e E d0 c dr) (hkc : kc ≤ K) {K' : ℕ} (hK : K ≤ K') : EndRamp h K' kc a b e E d0 c dr where
  S := C.S
  Λ := C.Λ
  P q := upto K (C.P q)
  R q := upto K (C.R q)
  CL := upto K C.CL
  CR := upto K C.CR
  sΛ := C.sΛ
  P0 q := upto_ge (C.P0 q) hK
  R0 q := upto_ge (C.R0 q) hK
  L0 := upto_ge C.L0 hK
  C0 := upto_ge C.C0 hK
  flatB := by rw [upto_le _ (Nat.zero_le _), upto_le _ (Nat.zero_le _)]; exact C.flatB
  flatL k _ := by
    rcases Nat.lt_or_ge k K with i | i
    · rw [upto_le _ i.le, upto_le _ i.le, upto_le _ i, upto_le _ i]; exact C.flatL k i
    · have j : K ≤ k+1 := by omega
      rw [upto_ge (C.P0 _) i, upto_ge (C.R0 _) i, upto_ge (C.P0 _) j, upto_ge (C.R0 _) j]
      exact Psd_zero fun x y => by rw [rgt_zero, lft_zero]; ring
  segB s hs σ hσ := by rw [upto_le _ (Nat.zero_le _), upto_le _ (Nat.zero_le _)]; exact C.segB s hs σ hσ
  segL s hs σ hσ k _ := by
    rcases Nat.lt_or_ge k K with i | i
    · rw [upto_le _ i.le, upto_le _ i.le, upto_le _ i.le, upto_le _ i.le, upto_le _ i, upto_le _ i]; exact C.segL s hs σ hσ k i
    · have j : K ≤ k+1 := by omega
      rw [upto_ge (C.P0 _) i, upto_ge (C.P0 _) i, upto_ge (C.P0 _) i, upto_ge (C.R0 _) i, upto_ge (C.P0 _) j, upto_ge (C.R0 _) j]
      exact Psd_zero fun x y => by rw [rgt_zero, lft_zero, ite_eq_right (by omega)]; ring
  left := by rw [upto_le _ (Nat.zero_le _)]; exact C.left
  levL k _ := by
    rcases Nat.lt_or_ge k K with i | i
    · rw [upto_le _ i.le, upto_le _ i.le, upto_le _ i]; exact C.levL k i
    · rw [upto_ge C.L0 i, upto_ge (C.R0 _) i, upto_ge C.L0 (by omega : K ≤ k+1)]
      exact Psd_zero fun x y => by rw [rgt_zero]; ring
  right := by rw [upto_le _ (Nat.zero_le _)]; exact C.right
  levR k _ := by
    rcases Nat.lt_or_ge k K with i | i
    · rw [upto_le _ i.le, upto_le _ i.le, upto_le _ i]; exact C.levR k i
    · rw [upto_ge C.C0 i, upto_ge (C.P0 _) i, upto_ge C.C0 (by omega : K ≤ k+1)]
      exact Psd_zero fun x y => by rw [lft_zero]; ring

def EndHard.pad {C : EndRamp h K kc a b e E d0 c dr} {c' : ℝ} (X : EndHard C c') (hkc : kc ≤ K) {K' : ℕ} (hK : K ≤ K') : EndHard (C.pad hkc hK) c' where
  X := upto K X.X
  X0 := upto_ge X.X0 hK
  right := by rw [upto_le _ (Nat.zero_le _)]; exact X.right
  lev k _ := by
    show Psd (h+1+k+1) fun x y => lft (upto K X.X k) x y + upto K (C.P 0) k x y - upto K X.X (k+1) x y
    rcases Nat.lt_or_ge k K with i | i
    · rw [upto_le _ i.le, upto_le _ i.le, upto_le _ i]; exact X.lev k i
    · rw [upto_ge X.X0 i, upto_ge (C.P0 _) i, upto_ge X.X0 (by omega : K ≤ k+1)]
      exact Psd_zero fun x y => by rw [lft_zero]; ring
  short k _ := by
    show Psd (h+1+k) fun x y => upto K C.CL k x y + upto K X.X k x y
    rcases Nat.lt_or_ge k K with i | i
    · rw [upto_le _ i.le, upto_le _ i.le]; exact X.short k i
    · rw [upto_ge C.L0 i, upto_ge X.X0 i]
      exact Psd_zero fun x y => by ring

end
end Theory.KitaevCut.Window
