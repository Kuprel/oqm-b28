import FirstHitOne

/-! The normalized second row is below the first through two steps past the size of the ring. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.FirstHit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

theorem size_factor (n k : ℕ) (hl : 2 ≤ k) (hs : k ≤ n+3+2) :
    (n+3+k)*(k-2) ≤ 2*((n+3)*(k-1)) := by
  zify [hl,show 1 ≤ k by omega] at *
  nlinarith only [mul_nonneg (show 0 ≤ (k:ℤ) by omega) (show 0 ≤ n+3+2-(k:ℤ) by omega)]

theorem second_row_upper (n k j : ℕ) (hl : 2 ≤ k) (hs : k ≤ n+3+2) (hj : j ≤ k) :
    k*entry n k 2 j ≤ (k-j)*bin2 n k 2 j := by
  have hn : 0 < 2*((n+3)*(k-1)) := by
    have h : 0 < k-1 := by omega
    positivity
  have h : j*entry n k 2 j ≤ (k-j)*(bin2 n k 2 j-entry n k 2 j) := by
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      _ = 2*j*((n+3)*(k-1))*entry n k 2 j := by ring
      _ ≤ _ := odds_bound n k 2 j hl hj
      _ ≤ 2*((n+3)*(k-1))*(k-j)*(bin2 n k 2 j-entry n k 2 j) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (size_factor n k hl hs))
      _ = _ := by ring
  rw [Nat.mul_sub] at h
  have hd := Nat.mul_le_mul_left (k-j) (cell_bound n k 2 j)
  have he := Nat.add_le_of_le_sub hd h
  rwa [← add_mul,Nat.add_sub_of_le hj] at he

theorem first_two (n k j : ℕ) (hl : 2 ≤ k) (hs : k ≤ n+3+2) (hj : j ≤ k) :
    entry n k 2 j * bin2 n k 1 j ≤ entry n k 1 j * bin2 n k 2 j := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
  calc
    _ = k*entry n k 2 j * bin2 n k 1 j := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (second_row_upper n k j hl hs hj)
    _ = (k-j)*bin2 n k 1 j * bin2 n k 2 j := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (first_row_lower n k j)
    _ = _ := by ring

theorem dense (n k i j d : ℕ) (hk : k = (n+3)^2)
    (hi : i ≤ k) (hj : j ≤ k) (li : k-i ≤ d*i) (lj : k-j ≤ d*j) :
    (n+2+d^2)*entry n k i j ≤ d^2*bin2 n k i j := by
  have hk' : 0 < k := by rw [hk];positivity
  have hp : 0 < i := by by_contra! h;rw [show i = 0 by omega] at li;simp at li;omega
  have hq : 0 < j := by by_contra! h;rw [show j = 0 by omega] at lj;simp at lj;omega
  have h0 : 0 < (n+3+k)*i*j := by positivity
  have eq : (n+3)*(k-1) = (n+3+k)*(n+2) := by
    rw [hk]
    zify [show 1 ≤ (n+3)^2 by exact Nat.succ_le_of_lt (by positivity)]
    ring
  have h : (n+2)*entry n k i j ≤ d^2*(bin2 n k i j-entry n k i j) := by
    apply Nat.le_of_mul_le_mul_left _ h0
    calc
      _ = i*j*((n+3)*(k-1))*entry n k i j := by rw [eq];ring
      _ ≤ _ := odds_bound n k i j hi hj
      _ ≤ (n+3+k)*(d*i)*(d*j)*(bin2 n k i j-entry n k i j) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ li) lj)
      _ = _ := by ring
  rw [Nat.mul_sub] at h
  rw [add_mul]
  exact Nat.add_le_of_le_sub (Nat.mul_le_mul_left _ (cell_bound n k i j)) h

end
end Theory.KitaevPauli.Ring.FirstHit
