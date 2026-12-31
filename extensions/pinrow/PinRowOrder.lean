import PinRowSeries

/-!
# How much the endpoint count may decrease
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PinRow
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def total (n k j : ℕ) := home n k j + away n k j

def Rule (n k : ℕ) (K : ℝ) : Prop :=
  ∀ i ≤ k, ∀ j ≤ k, i < j →
    (total n k i : ℝ)*home n k j ≤ K*((home n k i : ℝ)*total n k j)

theorem pair_order (ht : 0 < t) (htr : t < r) (hij : i ≤ j) :
    t^j*r^i ≤ t^i*r^j := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hij
  have he := pow_le_pow_left₀ ht.le htr.le b
  rw [pow_add,pow_add]
  have hr := ht.trans htr
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ t^i*r^i by positivity)]

theorem mix_order (hK : 1 ≤ K) {A B P Q : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hp : 0 ≤ P) (hpq : P ≤ Q) (hh : A ≤ K*B) :
    Q*A + P*B ≤ K*(Q*B+P*A) := by
  have h₁ := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hpq)
  have h₂ := mul_le_mul_of_nonneg_right hK (mul_nonneg hp (add_nonneg ha hb))
  linarith only [h₁,h₂]

def term (n k : ℕ) (t r : ℝ) (i j : ℕ) :=
  (t^i * total n k i) * (r^j * home n k j)

theorem ordered (ht : 0 < t) (htr : t < r) (hK : 1 ≤ K)
    (rule : Rule n k K) (hi : i ≤ k) (hj : j ≤ k) (hij : i ≤ j) :
    term n k t r i j + term n k t r j i ≤
      K*(term n k r t i j + term n k r t j i) := by
  have hr := ht.trans htr
  rcases hij.eq_or_lt with e|e
  · subst j
    unfold term
    have h := mul_le_mul_of_nonneg_right hK
      (show 0 ≤ (r^i * total n k i) * (t^i * home n k i) by positivity)
    linarith only [h]
  have hh := mix_order hK (by positivity) (by positivity) (by positivity)
    (pair_order ht htr hij) (rule i hi j hj e)
  unfold term
  linarith only [hh]

theorem paired (ht : 0 < t) (htr : t < r) (hK : 1 ≤ K)
    (rule : Rule n k K) (hi : i ≤ k) (hj : j ≤ k) :
    term n k t r i j + term n k t r j i ≤
      K*(term n k r t i j + term n k r t j i) := by
  rcases le_total i j with e|e
  · exact ordered ht htr hK rule hi hj e
  · rw [add_comm,add_comm (term n k r t i j)]
    exact ordered ht htr hK rule hj hi e

end
end Theory.KitaevCut.PinRow
