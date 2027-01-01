import CutRaiseGrid
import CutPlusN22

/-!
# A negative component of the triangular involution at the 22-bit root
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.Raising
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization PackedCut Barrier CutBits
noncomputable section

variable {n k c : ℕ} {u v : Cube n → ℝ} {s t a b : ℝ}
variable {w y z : Cube n → ℤ} {p h m : ℤ}

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

noncomputable def bits : ∀ n, ℕ → Cube n
  | 0, _ => ()
  | n+1, j =>
    if j%2 = 0 then Sum.inl (bits n (j/2)) else Sum.inr (bits n (j/2))

/-- The occupied positions, starting from zero, are 4, 5, 8, 9, 10 and 15. -/
noncomputable def point : Cube 22 := bits 22 34608

theorem point_index : index 22 point = 34608 := by decide +kernel

theorem check22 : test (join 14 8 grid22.X) (join 14 8 grid22.Z) point < 0 := by
  decide +kernel

theorem counterexample : Failure 22 point :=
  block_failure (k := 14) (c := 8) (V := grid22.Y) (R := grid22.J)
    scalar22 blocks22 point check22

end
end Theory.KitaevCut.Raising
