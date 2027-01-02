import FirstHitLower

/-! Two moments of the number of events under the binomial expansion. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.FirstHit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {R : Type} [CommSemiring R]

def ray (a b : R) (k r : ℕ) := a ^ r * b ^ (k-r) * (((k+1).choose (r+1) : ℕ) : R)

theorem ray_sum (a b : R) (k : ℕ) :
    a * (∑ r ∈ Finset.range (k+1), ray a b k r) + b ^ (k+1) = (a+b) ^ (k+1) := by
  rw [add_pow,Finset.sum_range_succ' _ (k+1),Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [ray,pow_succ',Nat.succ_sub_succ_eq_sub]
    ring
  · simp

theorem ray_one (a b : R) (k r : ℕ) :
    ((r+1:ℕ):R) * ray a b k r = ((k+1:ℕ):R) * (a^r*b^(k-r)*(k.choose r:R)) := by
  have h := congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq k r)
  simp only [Nat.cast_mul] at h
  calc
    _ = a^r*b^(k-r)*(((k+1).choose (r+1):R) * ((r+1:ℕ):R)) := by unfold ray;ring
    _ = _ := by rw [← h];ring

theorem ray_first (a b : R) (k : ℕ) :
    (∑ r ∈ Finset.range (k+1), ((r+1:ℕ):R)*ray a b k r) =
      ((k+1:ℕ):R) * (a+b)^k := by
  simp only [ray_one,add_pow,Finset.mul_sum]

theorem ray_count (a b : R) (k : ℕ) :
    (∑ r ∈ Finset.range (k+1+1), (r:R)*(a^r*b^(k+1-r)*((k+1).choose r:R))) =
      ((k+1:ℕ):R) * a*(a+b)^k := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.succ_sub_succ_eq_sub]
  rw [mul_right_comm,← ray_first,Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold ray
  rw [pow_succ]
  ring

theorem ray_second (a b : R) (k : ℕ) :
    (∑ r ∈ Finset.range (k+1+1), ((r+1:ℕ):R)^2*ray a b (k+1) r) =
      ((k+2:ℕ):R) * ((a+b)^(k+1) + ((k+1:ℕ):R)*a*(a+b)^k) := by
  calc
    _ = (∑ r ∈ Finset.range (k+1+1), (((r+1:ℕ):R)*ray a b (k+1) r +
        ((k+2:ℕ):R)*((r:R)*(a^r*b^(k+1-r)*((k+1).choose r:R))))) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [sq,mul_assoc,ray_one]
          push_cast
          ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,ray_first,ray_count,mul_add]

end
end Theory.KitaevPauli.Ring.FirstHit
