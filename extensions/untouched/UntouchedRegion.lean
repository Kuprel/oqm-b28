import UntouchedCollision

/-! A range of adjacent comparisons with no fixed upper limit on either mark count. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Untouched
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

def region (N k i j : ℕ) :=
  N*i^2*(j-1) + i*(k-(i+1))*(k-j) ≤ N*(k-1)

theorem threshold (N k i j : ℕ) (hi : i+1 ≤ k) (hj : j ≤ k) (hp : 1 ≤ j)
    (h : region N k i j) :
    k*((N+k)*(k-(i+1))*(k-j)) ≤
      (k-i*j)*((i+1)*j*(N*(k-1)) + (N+k)*(k-(i+1))*(k-j)) := by
  unfold region at h
  have h0 : 1 ≤ k := by omega
  zify [hi,hj,hp,h0] at h ⊢
  have hx : (k:ℤ) - i*j ≤ ((k-i*j:ℕ):ℤ) := by omega
  have hy : 0 ≤ ((i:ℤ)+1)*j*(N*(k-1:ℤ)) + (N+(k:ℤ))*(k-(i+1:ℤ))*(k-j) := by
    have e : 0 ≤ (k:ℤ) - 1 := by omega
    have f : 0 ≤ (k:ℤ) - (i+1:ℤ) := by omega
    have g : 0 ≤ (k:ℤ) - j := by omega
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right hx hy)
  have hg : 0 ≤ (k:ℤ)*j := by positivity
  linarith only [mul_le_mul_of_nonneg_left h hg]

theorem next_upper (n k i j : ℕ) (hl : 2 ≤ k) (hi : i+1 ≤ k)
    (hj : j ≤ k) (hp : 1 ≤ j) (h : region (n+3) k i j) :
    k*entry n k (i+1) j ≤ (k-i*j)*bin2 n k (i+1) j := by
  let U := (i+1)*j*((n+3)*(k-1))
  let V := (n+3+k)*(k-(i+1))*(k-j)
  have ha : U*entry n k (i+1) j ≤ V*(bin2 n k (i+1) j-entry n k (i+1) j) :=
    odds_bound n k (i+1) j hi hj
  rw [Nat.mul_sub] at ha
  have hb : (U+V)*entry n k (i+1) j ≤ V*bin2 n k (i+1) j := by
    rw [add_mul]
    exact Nat.add_le_of_le_sub (Nat.mul_le_mul_left _ (cell_bound _ _ _ _)) ha
  have hc : 0 < U+V := by
    have hd : 0 < k-1 := by omega
    unfold U
    positivity
  have he : k*V ≤ (k-i*j)*(U+V) := threshold _ _ _ _ hi hj hp h
  apply Nat.le_of_mul_le_mul_left _ hc
  calc
    _ = k*((U+V)*entry n k (i+1) j) := by ring
    _ ≤ _ := Nat.mul_le_mul_left k hb
    _ = k*V*bin2 n k (i+1) j := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ he
    _ = _ := by ring

theorem adjacent (n k i j : ℕ) (hl : 2 ≤ k) (hk : k < n+3)
    (hi : i+1 ≤ k) (hj : j ≤ k) (h : region (n+3) k i j) :
    entry n k (i+1) j * bin2 n k i j ≤ entry n k i j * bin2 n k (i+1) j := by
  rcases Nat.eq_zero_or_pos j with he|hp
  · rw [he,first_column,first_column,mul_comm]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
  calc
    _ = k*entry n k (i+1) j * bin2 n k i j := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (next_upper n k i j hl hi hj hp h)
    _ = (k-i*j)*bin2 n k i j * bin2 n k (i+1) j := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (remain n k i j hk)
    _ = _ := by ring

end
end Theory.KitaevPauli.Ring.Untouched
