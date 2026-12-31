import PairDecayRemainder

/-!
# Many marked terms cancel in the two-path difference
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PairDecay
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {U V : Matrix ι ι ℂ} {u : ι → ℝ} {x y : ι → ℂ}
    {A B R M L δ f g : ℝ} {l : ℕ} {o : ι}

variable {v w : ℕ → ι → ℂ}

def reserve (l : ℕ) (A M : ℝ) :=
  max (2^l * (2*A^2*l)) ((2*A^2*l)/(M^2/2))

theorem reserve_pos (hl : 0 < l) (hA : 0 < A) (M : ℝ) : 0 < reserve l A M := by
  unfold reserve
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem sufficient (hM : 0 < M) (hr : 0 < r) (hB : 0 ≤ B)
    (hc : 2*A^2*l / (M^2/2) ≤ B) (he : 1-M^2 + M^2/2 ≤ r^l) :
    B*r^k*(1-M^2) + (2*A^2*l)*r^k ≤ B*r^(k+l) := by
  rw [pow_add]
  have h1 := (div_le_iff₀ (by positivity)).mp hc
  linarith only [mul_le_mul_of_nonneg_right h1 (pow_pos hr k).le,
    mul_le_mul_of_nonneg_left he (mul_nonneg hB (pow_pos hr k).le)]

theorem decay_area (h : Controls P U) (hp : P *ᵥ u = u) (hV : Controls P V)
    (hu : ∀ i, 0 < u i) (hv : ∀ k, v (k+1) = U *ᵥ v k)
    (hw : ∀ k, w (k+1) = U *ᵥ w k + V *ᵥ v k) (hw0 : w 0 = 0)
    (hd : ∀ k, Dom u (A*r^k) (v k)) (hA : 0 < A) (hr : 1/2 ≤ r) (hr' : r ≤ 1)
    (hl : 0 < l) (hM : 0 < M) (hm : ∀ i, M * u i ≤ (P^l) i o * u o)
    (he : 1-M^2 + M^2/2 ≤ r^l) (k : ℕ) :
    Area u (reserve l A M * r^k) (v k) (w k) := by
  have hr₀ : 0 < r := by linarith
  have ha := reserve_pos hl hA M
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k ≤ l
    · have hh : (k:ℝ) ≤ l := by exact_mod_cast hk
      have ht : 2*A^2*k ≤ 2*A^2*l := mul_le_mul_of_nonneg_left hh (by positivity)
      refine area_mono hu (small_cost h hp hV hu hv hw hw0 hd hA.le hr₀ hr' k) ?_
      refine (ht.trans (early hr hk (by positivity))).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos hr₀ k).le
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hk)
    rw [Nat.add_comm l j]
    have hj := area_contract (control_pow h l) (fix_pow hp l) (ih j (by omega))
      (by positivity) hu hM.le hm
    exact area_mono hu (add_cost h hp hV hu hv hw hd hA.le hr₀ hr' j l hj)
      (sufficient hM hr₀ ha.le (le_max_right _ _) he)

end
end Theory.KitaevCut.PairDecay
