import ExcursionPencil

/-!
# A finite comparison by two by two minors

No hypothesis on signs of the coefficient rows is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Excursions
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Susceptibility
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

open InverseMoment

def Ordered (P Q : Polynomial ℤ) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ max P.natDegree Q.natDegree →
    P.coeff j * Q.coeff i ≤ P.coeff i * Q.coeff j

theorem ordered_powers (ha : 0 < a) (hab : a < b) (hij : i ≤ j) :
    b^i * a^j ≤ a^i * b^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add,pow_add,← mul_assoc,← mul_assoc,mul_comm (b^i)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab.le k)
    (mul_nonneg (pow_nonneg ha.le i) (pow_nonneg (ha.trans hab).le i))

theorem symmetrize (P Q : ℕ → ℝ) (s : Finset ℕ) (ha : 0 < a) (hab : a < b)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i < j → P j * Q i ≤ P i * Q j) :
    (∑ i ∈ s, P i*b^i) * (∑ i ∈ s, Q i*a^i) ≤
    (∑ i ∈ s, P i*a^i) * (∑ i ∈ s, Q i*b^i) := by
  have ht : ∀ i ∈ s, ∀ j ∈ s,
      (P i*b^i)*(Q j*a^j) + (Q i*a^i)*(P j*b^j) ≤
      (P i*a^i)*(Q j*b^j) + (Q i*b^i)*(P j*a^j) := by
    intro i hi j hj
    rcases lt_trichotomy i j with h|h|h
    · linarith only [mul_nonneg (sub_nonneg.mpr (ho i hi j hj h))
        (sub_nonneg.mpr (ordered_powers ha hab h.le))]
    · rw [h]
      exact le_of_eq (by ring)
    · linarith only [mul_nonneg (sub_nonneg.mpr (ho j hj i hi h))
        (sub_nonneg.mpr (ordered_powers ha hab h.le))]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [two_mul,two_mul]
  conv_lhs => rhs; rw [mul_comm]
  conv_rhs => rhs; rw [mul_comm]
  simp only [Finset.sum_mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum (ht i hi)

theorem compare (ha : 0 < a) (hab : a < b) {P Q : Polynomial ℤ} (h : Ordered P Q) :
    evaluate b P * evaluate a Q ≤ evaluate a P * evaluate b Q := by
  let k := max P.natDegree Q.natDegree + 1
  have hp : P.natDegree < k := Nat.lt_succ_of_le (le_max_left _ _)
  have hq : Q.natDegree < k := Nat.lt_succ_of_le (le_max_right _ _)
  simp only [evaluate,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_eq_sum_range' _ hp,
    Polynomial.eval₂_eq_sum_range' _ hq,Int.coe_castRingHom]
  refine symmetrize (fun i => (P.coeff i:ℝ)) (fun i => (Q.coeff i:ℝ)) _ ha hab ?_
  intro i _ j hj hij
  exact_mod_cast h i j hij (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

end
end Theory.KitaevCut.Excursions
