import CentralCopies

/-!
# A count bound via copies when the number of marks is small
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Central
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem choose_compare (hj : 5*j ≤ k) :
    4^j * (2*k).choose j ≤ 9^j * k.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    rw [mul_assoc,mul_assoc (9^_),Nat.choose_succ_right_eq,Nat.choose_succ_right_eq,pow_succ,pow_succ]
    have h := Nat.mul_le_mul (ih (by omega)) (show 4*(2*k-j) ≤ 9*(k-j) by omega)
    convert h using 1 <;> ring

def amount (n : ℕ) := 2^(32*(n+3))

/-- The count at one prescribed index, compared to its binomial reference. -/
def High (n j : ℕ) : Prop := reference n j ≤ amount n * count n (steps n) j

theorem ratio_reduce {D J : ℕ} (h : 9^J ≤ D * 4^J) (hs : j ≤ J) :
    9^j ≤ D * 4^j := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [pow_add,pow_add,← mul_assoc] at h
  have he : 4^r ≤ 9^r := Nat.pow_le_pow_left (by decide) r
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ he).trans h) (by positivity)

theorem ratio_amount (n : ℕ) : 9^(27*(n+3)) ≤ amount n * 4^(27*(n+3)) := by
  unfold amount
  rw [pow_mul,pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by decide : 9^27 ≤ 2^32 * 4^27) _

theorem ratio_trans {u v P Q D : ℕ} (hu : 0 < u) (h : u*P ≤ v*Q)
    (he : v ≤ D*u) : P ≤ D*Q := by
  have ht : u*P ≤ u*(D*Q) := by
    rw [mul_left_comm u, ← mul_assoc D]
    exact h.trans (Nat.mul_le_mul_right _ he)
  exact Nat.le_of_mul_le_mul_left ht hu

theorem choose_short (hj : 5*j ≤ k) (hs : j ≤ 27*(n+3)) :
    (2*k).choose j ≤ amount n * k.choose j := by
  have he : 9^j ≤ amount n * 4^j := ratio_reduce (ratio_amount n) hs
  exact ratio_trans (by positivity : 0 < 4^j) (choose_compare hj) he

theorem high_short (hj : 5*j ≤ steps n) (hs : j ≤ 27*(n+3)) : High n j := by
  apply le_trans _ (Nat.mul_le_mul_left (amount n) (copies n (show j ≤ steps n by omega)))
  have ht := Nat.mul_le_mul_left ((n+3)^(steps n)) (choose_short hj hs)
  rw [mul_left_comm ((n+3)^(steps n)) (amount n)] at ht
  exact ht

end
end Theory.KitaevPauli.Ring.Central
