import BoxesPass

/-!
# A comparison touching an axis suffices twice
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Boxes
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open PathGap

theorem Corners.ratio (h : Corners n k m) (hi : i ≤ j) (hj : j ≤ m) :
    k.choose i ^ 2 * entry n k j j ≤ k.choose j ^ 2 * entry n k i i := by
  have ha := h 0 i j j (Nat.zero_le _) hi hj hj
  have hb := h i 0 j i hi (Nat.zero_le _) hj (hi.trans hj)
  simp only [first_row,first_column,bin2,Nat.choose_zero_right,mul_one] at ha hb
  have hp : 0 < 2^(n+2)*(n+3)^k := by positivity
  have he : k.choose i * entry n k j j ≤ k.choose j * entry n k j i := by
    apply Nat.le_of_mul_le_mul_left _ hp
    exact (mul_assoc _ _ _).ge.trans (ha.trans (by ring_nf; exact le_rfl))
  have hf : k.choose i * entry n k j i ≤ k.choose j * entry n k i i := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← mul_assoc,← mul_assoc]
    exact hb
  calc
    _ = k.choose i * (k.choose i * entry n k j j) := by ring
    _ ≤ k.choose i * (k.choose j * entry n k j i) := Nat.mul_le_mul_left _ he
    _ = k.choose j * (k.choose i * entry n k j i) := by ring
    _ ≤ k.choose j * (k.choose j * entry n k i i) := Nat.mul_le_mul_left _ hf
    _ = _ := by ring

theorem Pass.down (h : Pass n j) (hj : j ≤ trials n)
    (hr : (trials n).choose i ^ 2 * entry n (trials n) j j ≤
          (trials n).choose j ^ 2 * entry n (trials n) i i) : Pass n i := by
  have hp : 0 < (trials n).choose j ^ 2 := pow_pos (Nat.choose_pos hj) _
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = (trials n).choose i ^ 2 * reference n j ^ 2 := by
      simp only [reference,trials,steps]
      ring
    _ ≤ (trials n).choose i ^ 2 * (2^(67*(n+3)) * entry n (trials n) j j) :=
      Nat.mul_le_mul_left _ h
    _ = 2^(67*(n+3)) * ((trials n).choose i ^ 2 * entry n (trials n) j j) := by ring
    _ ≤ 2^(67*(n+3)) * ((trials n).choose j ^ 2 * entry n (trials n) i i) :=
      Nat.mul_le_mul_left _ hr
    _ = _ := by ring

end
end Theory.KitaevPauli.Ring.Boxes
