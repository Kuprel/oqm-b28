import ReturnPositive

/-!
# The first four comparisons, with no size or length cutoff

Only indices four and above are left in the adjacent-count criterion.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.Returns
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem strict_excess (n : ℕ) (hj : 0 < j) (ht : j ≤ 3) (hl : j ≤ k) :
    0 < excess n k j := by
  have hk (m : ℕ) (h : m ≤ k) : ∃ r, k = r+m := ⟨k-m,by omega⟩
  interval_cases j
  · obtain ⟨r,rfl⟩ := hk 1 hl
    exact lt_of_lt_of_le (mul_pos (by norm_num) (base_pos n _)) (first_bound n r)
  · obtain ⟨r,rfl⟩ := hk 2 hl
    have h := base_pos n (r+2)
    exact lt_of_lt_of_le (mul_pos (by positivity) h) (second_bound n (r+1))
  obtain ⟨r,rfl⟩ := hk 3 hl
  exact third_bound n r

theorem strict_counts (n : ℕ) (hj : 0 < j) (ht : j ≤ 3) (hl : j ≤ k) :
    (j+1)*count n k (j+1) < (2*k-j)*count n k j := by
  have h := strict_excess n hj ht hl
  rw [excess,sub_pos] at h
  have he : (2*(k:ℝ)-j) = ((2*k-j:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [he] at h
  unfold allC at h
  exact_mod_cast h

theorem initial_comparisons (n k : ℕ) :
    count n k 1 = 2*k*count n k 0 ∧
    ∀ j : ℕ, 0 < j → j ≤ 3 → j ≤ k →
      (j+1)*count n k (j+1) < (2*k-j)*count n k j :=
  ⟨first n k,fun _ hj ht hl => strict_counts n hj ht hl⟩

def TailOrder (n k : ℕ) : Prop :=
  ∀ j : ℕ, 4 ≤ j → j < k → (j+1)*count n k (j+1) ≤ (2*k-j)*count n k j

theorem tail_iff (n k : ℕ) : TailOrder n k ↔ Adjacent n k := by
  refine ⟨fun h j hj => ?_,fun h j _ hj => h j hj⟩
  by_cases hp : j = 0
  · simp [hp,first]
  by_cases ht : j ≤ 3
  · exact (strict_counts n (by omega : 0 < j) ht hj.le).le
  exact h j (by omega) hj

theorem short (n : ℕ) (hk : k ≤ 4) : Adjacent n k :=
  (tail_iff n k).mp fun _ _ _ => by omega

theorem single_of_tail (h : ∀ m, ∃ n ≥ m, TailOrder n ((n+3)^2))
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_counts _ hp hpos
  intro m
  obtain ⟨n,hn,he⟩ := h m
  exact ⟨n,hn,(tail_iff n _).mp he⟩

end
end Theory.KitaevPauli.Ring.Returns
