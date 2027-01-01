import MarkRunMoments

/-!
# The mean number of extra moves increases with the total number of marks
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.MarkRun
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter PathGap Central
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a r s t p q K x y α β d δ ε ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

def copiesMean (n k j : ℕ) : ℝ :=
  ((k-j:ℕ):ℝ) * count n k j / count n k (j+1)

def extrasMean (n k j : ℕ) : ℝ := (j:ℝ)+1-copiesMean n k j

theorem positive (n : ℕ) (hj : j ≤ k) : 0 < (count n k j:ℝ) := by
  have hc := Nat.choose_pos hj
  have ht : 0 < count n k j := lt_of_lt_of_le (by positivity) (copies n hj)
  exact_mod_cast ht

theorem copies_next (n : ℕ) (h : j+2 ≤ k) :
    copiesMean n k (j+1) ≤ 1 + copiesMean n k j := by
  have hv := variance (Finset.range (k+1)) (weight n k (j+2)) (fun i => j+2-i)
  rw [mean n k (j+1),total,second] at hv
  have hp : 0 < k-(j+1) := by omega
  have he : (k-(j+1))*count n k (j+1)^2 ≤
      count n k (j+2)*(count n k (j+1) + (k-j)*count n k j) := by
    apply Nat.le_of_mul_le_mul_left _ hp
    apply le_trans _ (hv.trans (by ring_nf; exact le_rfl))
    exact (by ring : _ = ((k-(j+1))*count n k (j+1))^2).le
  have hh : ((k-(j+1):ℕ):ℝ)*(count n k (j+1):ℝ)^2 ≤
      (count n k (j+2):ℝ)*(count n k (j+1) + ((k-j:ℕ):ℝ)*count n k j) :=
    by exact_mod_cast he
  have h1 := positive n (show j+1 ≤ k by omega)
  have h2 := positive n h
  unfold copiesMean
  field_simp
  linarith only [hh]

theorem extra_mono (n : ℕ) (hj : j ≤ l) (hl : l < k) :
    extrasMean n k j ≤ extrasMean n k l := by
  induction l,hj using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih =>
    apply (ih (by omega)).trans
    have he := copies_next n (show l+2 ≤ k by omega)
    unfold extrasMean
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [he]

end
end Theory.KitaevPauli.Ring.MarkRun
