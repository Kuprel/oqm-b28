import ReturnProfile

/-!
# Two sufficient shape conditions for a single transition

An additional transition would force a violation of both conditions
at every sufficiently large length.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Return
open Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}


open InverseMoment

def Falling (n m : ℕ) : Prop :=
  ∀ i < 2*m, profile n m (i+1) ≤ profile n m i

def ConcaveLog (n m : ℕ) : Prop :=
  ∀ i, i+2 ≤ 2*m → profile n m i * profile n m (i+2) ≤ (profile n m (i+1))^2

theorem falling_of_concave (h : ConcaveLog n m) : Falling n m := by
  intro i hi
  induction i with
  | zero =>
    obtain ⟨h₀,h₁⟩ := profile_start n (show 0 < m by omega)
    simp only [h₀,h₁,le_refl]
  | succ i ih =>
    have hp := (range_profile n m i (by omega)).1
    have hq := (range_profile n m (i+1) (by omega)).1
    apply le_of_mul_le_mul_left _ hp
    apply (h i (by omega)).trans
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (ih (by omega)) hq.le

theorem falling_global (h : Falling n m) : Antitone (profile n m) := by
  apply antitone_nat_of_succ_le
  intro i
  by_cases hi : i < 2*m
  · exact h i hi
  rw [profile_end n m _ (by omega)]
  rcases lt_or_ge (2*m) i with he|he
  · exact (profile_end n m i he).ge
  exact (range_profile n m i he).1.le

theorem split_of_falling (h : Falling n (n*n)) : Split (witness n) := by
  have he : ∃ i, 0 ≤ (witness n).coeff i :=
    ⟨(witness n).natDegree+1,by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]⟩
  refine ⟨Nat.find he,fun i hi => le_of_not_ge (Nat.find_min he hi),fun i hi => ?_⟩
  by_cases hx : 4*(n*n) < i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((degree_witness n).trans_lt hx)]
  apply (profile_order n i (by omega)).mpr
  exact (falling_global h hi).trans ((profile_order n _ (by omega)).mp (Nat.find_spec he))

theorem single_of_falling
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ∀ k : ℕ, ∃ n ≥ k, Falling n (n*n)) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply Return.single_of_split hp
  intro k
  obtain ⟨n,hn,hs⟩ := h k
  exact ⟨n,hn,split_of_falling hs⟩

theorem single_of_concave
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ∀ k : ℕ, ∃ n ≥ k, ConcaveLog n (n*n)) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single_of_falling hp
  intro k
  obtain ⟨n,hn,hs⟩ := h k
  exact ⟨n,hn,falling_of_concave hs⟩

theorem rise_if_multiple
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ k : ℕ, ∀ n ≥ k, ∃ i < 2*(n*n),
      profile n (n*n) i < profile n (n*n) (i+1) := by
  have hz : ¬ ∀ k : ℕ, ∃ n ≥ k, Falling n (n*n) := fun ht => h (single_of_falling hp ht)
  unfold Falling at hz
  push Not at hz
  exact hz

end
end Theory.KitaevCut.Return
