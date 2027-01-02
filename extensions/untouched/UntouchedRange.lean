import UntouchedRegion

/-! A simple sufficient range for the adjacent comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Untouched
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

theorem in_range (N k i j : ℕ) (hp : 0 < i)
    (hl : 2*i^2*(j-1) + 1 ≤ k) (hs : 2*i*k ≤ N) :
    region N k i j := by
  unfold region
  have ha : 2*i^2*(j-1) ≤ k-1 := by omega
  have hb : 2*i*(k-(i+1))*(k-j) ≤ N*(k-1) := by
    calc
      _ = 2*i*(k-j)*(k-(i+1)) := by ring
      _ ≤ 2*i*k*(k-1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        (by omega)
      _ ≤ _ := Nat.mul_le_mul_right _ hs
  nlinarith only [Nat.mul_le_mul_left N ha,hb]

theorem interval (n k i j : ℕ) (hp : 0 < i) (hi : i+1 ≤ k) (hj : j ≤ k)
    (hl : 2*i^2*(j-1)+1 ≤ k) (hs : 2*i*k ≤ n+3) :
    entry n k (i+1) j * bin2 n k i j ≤ entry n k i j * bin2 n k (i+1) j := by
  have hk : k < n+3 := by nlinarith only [hs,hp,hi]
  exact adjacent n k i j (by omega) hk hi hj (in_range _ _ _ _ hp hl hs)

end
end Theory.KitaevPauli.Ring.Untouched
