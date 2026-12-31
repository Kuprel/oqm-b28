import BoxesTriangle

/-!
# Extending the adjacent comparisons to arbitrary rectangles
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Boxes
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

variable {l h : ℕ}

def Local (n k m : ℕ) : Prop := ∀ i j : ℕ, i < m → j < m → i+j+2 ≤ k →
  entry n k i j * entry n k (i+1) (j+1) ≤ entry n k (i+1) j * entry n k i (j+1)

def Corners (n k m : ℕ) : Prop := ∀ i j h l : ℕ, i ≤ h → j ≤ l → h ≤ m → l ≤ m →
  entry n k i j * entry n k h l ≤ entry n k h j * entry n k i l

theorem glue {a b c d e f : ℕ} (h : a*d ≤ b*c) (g : c*f ≤ d*e) (hp : 0 < d) :
    a*f ≤ b*e := by
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = a*d*f := by ring
    _ ≤ b*c*f := Nat.mul_le_mul_right _ h
    _ = b*(c*f) := by ring
    _ ≤ b*(d*e) := Nat.mul_le_mul_left _ g
    _ = _ := by ring

theorem band (H : Local n k m) (hi : i < m) (hj : j ≤ l) (hl : l ≤ m)
    (hk : i+1+l ≤ k) :
    entry n k i j * entry n k (i+1) l ≤ entry n k (i+1) j * entry n k i l := by
  induction l, hj using Nat.le_induction with
  | base => exact (Nat.mul_comm _ _).le
  | succ l _ ih =>
    exact glue (ih (by omega) (by omega)) (H i l hi (by omega) (by omega))
      (inside n (by omega))

theorem rectangle (H : Local n k m) (hi : i ≤ h) (hj : j ≤ l) (hh : h ≤ m)
    (hl : l ≤ m) (hk : h+l ≤ k) :
    entry n k i j * entry n k h l ≤ entry n k i l * entry n k h j := by
  induction h, hi using Nat.le_induction with
  | base => exact (Nat.mul_comm _ _).le
  | succ h _ ih =>
    have hb := band H (show h < m by omega) hj hl (by omega)
    rw [mul_comm (entry n k (h+1) j)] at hb
    exact glue (ih (by omega) (by omega)) hb (inside n (by omega))

theorem Local.corners (H : Local n k m) : Corners n k m := by
  intro i j h l hi hj hh hl
  by_cases ht : h+l ≤ k
  · rw [mul_comm (entry n k h j)]
    exact rectangle H hi hj hh hl ht
  rw [outside n (by omega : k < h+l),mul_zero]
  exact Nat.zero_le _

theorem corners_iff : Corners n k m ↔ Local n k m :=
  ⟨fun h i j hi hj _ => h i j _ _ (by omega) (by omega) hi hj, Local.corners⟩

end
end Theory.KitaevPauli.Ring.Boxes
