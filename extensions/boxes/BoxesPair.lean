import BoxesCorners

/-!
# From a sign on every rectangle to the weighted covariance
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

theorem paired {A B : ℕ → ℝ} (S : Finset ℕ)
    (H : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → A i * B j ≤ A j * B i) :
    (∑ i ∈ S, A i) * (∑ j ∈ S, j * B j) ≤
      (∑ i ∈ S, i * A i) * (∑ j ∈ S, B j) := by
  have hk (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (he : i ≤ j) :
      A i * (j * B j) + A j * (i * B i) ≤ (i * A i) * B j + (j * A j) * B i := by
    have h : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast he)
    linarith only [mul_le_mul_of_nonneg_left (H i hi j hj he) h]
  have aux : (∑ i ∈ S, ∑ j ∈ S, (A i * (j * B j) + A j * (i * B i))) ≤
      ∑ i ∈ S, ∑ j ∈ S, ((i * A i) * B j + (j * A j) * B i) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    rcases le_total i j with h|h
    · exact hk i j hi hj h
    linarith only [hk j i hj hi h]
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at aux
  linarith only [aux]

theorem weight_corners (H : Corners n k m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hi : i ≤ h) (hj : j ≤ l) (hh : h ≤ m) (hl : l ≤ m) :
    weight n k i j x y * weight n k h l x y ≤ weight n k i l x y * weight n k h j x y := by
  have he : (entry n k i j:ℝ) * entry n k h l ≤ (entry n k h j:ℝ) * entry n k i l := by
    exact_mod_cast H i j h l hi hj hh hl
  unfold Duo.weight
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ y^j*y^l*x^i*x^h by positivity)]

theorem paired_weight (H : Corners n k k) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    sumFree x y n k * average n k (fun i j => i*(j:ℝ)) x y ≤
      average n k (fun i _ => i) x y * average n k (fun _ j => j) x y := by
  let w (i j : ℕ) := weight n k i j x y
  let S := Finset.range (k+1)
  let A (i : ℕ) := ∑ j ∈ S, w i j
  let B (i : ℕ) := ∑ j ∈ S, j*w i j
  have hk : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → A i * B j ≤ A j * B i := by
    intro i _ j hj h
    rw [mul_comm (A j)]
    exact paired S (A := w i) (B := w j) fun r _ s hs hrs =>
      weight_corners H hx hy h hrs (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        (Nat.le_of_lt_succ (Finset.mem_range.mp hs))
  simpa only [free_sum,average,A,B,S,w,Finset.mul_sum,mul_assoc] using paired S hk

theorem nonpositive (H : Local n k k) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    covariance n k x y ≤ 0 := by
  have ht := free_pos hx hy n k
  rw [covariance,sub_nonpos,mean,mean,mean]
  field_simp
  linarith only [paired_weight H.corners hx hy]

end
end Theory.KitaevPauli.Ring.Boxes
