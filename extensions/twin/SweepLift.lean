import SweepNode

/-! A symmetric end matrix gives an admissible end contribution. This allows
the two endpoints of an interval to use different completions of the square. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Window
noncomputable section

variable {h K kc a b : ℕ} {e E d c c' : ℝ} {dr : ℕ → ℝ}

def RampCert.asEnd (C : RampCert h K kc a b e E d c dr) : EndRamp h K kc a b e E d c dr where
  S := C.S
  Λ q x y := 2 * LJ h (C.Λ q) x y - L2 h (C.Λ q) x y
  P := C.P
  R := C.R
  CL := C.CL
  CR := C.CR
  sΛ := by
    intro q z hz n lo hn φ
    rw [Q_sub, Q_smul]
    exact soft_win hz hn (C.sΛ q) φ
  P0 := C.P0
  R0 := C.R0
  L0 := C.L0
  C0 := C.C0
  flatB := C.flatB
  flatL := C.flatL
  segB := C.segB
  segL := C.segL
  left := C.left
  levL := C.levL
  right := C.right
  levR := C.levR

def HardCert.asEnd {C : RampCert h K kc a b e E d c dr} (X : HardCert C c') : EndHard C.asEnd c' where
  X := X.X
  X0 := X.X0
  right := X.right
  lev := X.lev
  short := X.short

end
end Theory.KitaevCut.Window

namespace Theory.KitaevCut.Count.Lift
theorem NodeW.asEnd {n : NumW} (A : NodeW n) : EndNode n := by
  obtain ⟨C, ⟨X⟩⟩ := A
  exact ⟨C.asEnd, ⟨X.asEnd⟩⟩
end Theory.KitaevCut.Count.Lift
