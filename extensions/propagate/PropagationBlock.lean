import PropagationThreshold

/-!
# Recovering a finite energy bound from a single response
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Propagation
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {u : Cube n → ℝ}

theorem small_bit (ht : 0 < t) (hr : 0 < r) (hrt : r ≤ t) (hy : 0 ≤ y)
    (h : response t r s u i ≤ y) :
    s * (u ⬝ᵥ (bit n i *ᵥ u)) ≤ t*y := by
  have a := (div_le_iff₀ (field_pos ht hr i)).mp h
  have b : field t r i ≤ t := by unfold field;split <;> linarith
  rw [mul_comm t]
  exact a.trans (mul_le_mul_of_nonneg_left b hy)

theorem row_expectation (ht : 0 < t) (hr : 0 < r) (hrt : r ≤ t)
    {u : Cube (n+1+m) → ℝ} (hy : 0 ≤ y)
    (h : ∀ i ≤ m, response t r s u i ≤ y) :
    s * (u ⬝ᵥ (row t n m *ᵥ u)) ≤ t*(t+2)*(m+1)*y := by
  have a := small_bit ht hr hrt hy (h 0 (Nat.zero_le _))
  rw [bit_first] at a
  have b := Finset.sum_le_sum (s := Finset.range m) fun i hi =>
    small_bit ht hr hrt hy (h (i+1) (Finset.mem_range.mp hi))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum] at b
  rw [row,add_mulVec,smul_mulVec,smul_mulVec,Matrix.sum_mulVec,dotProduct_add,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,dotProduct_sum]
  linarith only [mul_le_mul_of_nonneg_left a ht.le,
    mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ t+2),mul_nonneg ht.le hy]

def slope (t : ℝ) (m : ℕ) := 2*t*(t+2)*(m+1)

theorem small_block_energy (ht : 0 < t) (hr : 0 < r) (hrt : r ≤ t)
    {u : Cube (n+1+m) → ℝ} (hs : 0 ≤ s) (hu : Good (charge t r (n+1+m)) u s)
    (hn : 2 ≤ n) (hy : 0 < y)
    (h : response t r s u 0 ≤ threshold t m y) :
    total t m ≤ (1+t-r)^2 + slope t m*y := by
  have ha := response_small ht hr hrt hs hu (show m+2 < n+1+m by omega) hy h
  have hb := row_expectation ht hr hrt hy.le ha
  have hc := front_le (n := n) (m := m) ht (show 0 ≤ u from hu.nonneg)
  apply (block_bound ht hrt hu).trans
  rw [slope]
  linarith only [hb,mul_le_mul_of_nonneg_left hc hs]

theorem at_boundary (ht : 0 < t) (hr : 0 < r) (n : ℕ) :
    response t r (signed t r n) (state t r n) 0 = deficit t r n / r := by
  rw [response,bit_first,deficit_eq ht hr.le];simp [field]

theorem small_bond_energy (ht : 0 < t) (hr : 0 < r) (hrt : r ≤ t)
    (hm : m+2 ≤ n) (hy : 0 < y)
    (h : deficit t r n / r ≤ threshold t m y) :
    total t m ≤ (1+t-r)^2 + slope t m*y := by
  rw [← at_boundary ht hr n] at h
  let i := n-m
  have hi : 2 ≤ i := by unfold i;omega
  have he : n+1 = i+1+m := by unfold i;omega
  have g (k : ℕ) (he' : k = i+1+m) {v : Cube k → ℝ} {s : ℝ}
      (hv : Good (charge t r k) v s) (hs : 0 ≤ s)
      (hd : response t r s v 0 ≤ threshold t m y) :
      total t m ≤ (1+t-r)^2 + slope t m*y := by
    subst k
    exact small_block_energy ht hr hrt hs hv hi hy hd
  exact g (n+1) he (s := signed t r n) (state_good ht hr.le n)
    (signed_pos ht hr.le n).le h

end
end Theory.KitaevCut.Propagation
