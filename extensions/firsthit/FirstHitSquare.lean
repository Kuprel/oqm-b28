import FirstHitExpansion

/-! A coefficientwise second moment estimate, using only natural numbers. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.FirstHit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

theorem square_le (s : Finset ℕ) (w : ℕ → ℕ) :
    (∑ r ∈ s, (r+1)*w r)^2 ≤ (∑ r ∈ s, w r)*(∑ r ∈ s,(r+1)^2*w r) := by
  have hi : (∑ r ∈ s, ∑ t ∈ s, ((r+1)*w r*((t+1)*w t) + (r+1)*w r*((t+1)*w t))) ≤
      ∑ r ∈ s, ∑ t ∈ s, (w r*((t+1)^2*w t) + (r+1)^2*w r*w t) := by
    refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun t _ => ?_
    have h : (r+1)*(t+1)+(r+1)*(t+1) ≤ (t+1)^2+(r+1)^2 := by
      rcases le_total r t with h|h
      · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
        nlinarith only [Nat.zero_le (d^2)]
      · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
        nlinarith only [Nat.zero_le (d^2)]
    convert Nat.mul_le_mul_right (w r*w t) h using 1 <;> ring
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at hi
  rw [sq]
  nlinarith only [hi]

theorem sum_cell (s : Finset ℕ) (f : ℕ → Two) (i j : ℕ) :
    cell (∑ r ∈ s, f r) i j = ∑ r ∈ s, cell (f r) i j := by
  simp only [cell,finsetSum_coeff]

theorem nat_cell (a : ℕ) (p : Two) (i j : ℕ) :
    cell ((a:Two)*p) i j = a*cell p i j := by
  simp only [cell,coeff_natCast_mul,Nat.cast_id]

theorem add_cell (a b : Two) (i j : ℕ) :
    cell (a+b) i j = cell a i j + cell b i j := by simp only [cell,coeff_add]

theorem square_bound (n k i j : ℕ) :
    (k+2) * cell (Duo.row n ^ (k+1)) i j ^2 ≤
      cell (series n (k+1)) i j *
      (cell (Duo.row n ^ (k+1)) i j +
        (k+1) * cell (hazard n * Duo.row n ^ k) i j) := by
  let w := fun r => cell (ray (hazard n) (lone n) (k+1) r) i j
  have h := square_le (Finset.range (k+1+1)) w
  have e : hazard n + lone n = Duo.row n := by rw [add_comm,split_row]
  have h₁ := congrArg (fun p => cell p i j) (ray_first (hazard n) (lone n) (k+1))
  have h₂ := congrArg (fun p => cell p i j) (ray_second (hazard n) (lone n) k)
  simp only [e,sum_cell,nat_cell] at h₁
  simp only [e,sum_cell,add_cell,← Nat.cast_pow,nat_cell,mul_assoc] at h₂
  unfold w at h
  rw [h₁,h₂,← sum_cell,← series] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k+2 by omega)
  convert h using 1 <;> ring

end
end Theory.KitaevPauli.Ring.FirstHit
