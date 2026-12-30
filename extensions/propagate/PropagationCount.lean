import PropagationNear

/-!
# Counting comparison successes on blocks of consecutive lengths

If the left response stays above the tolerance, each success costs
a definite amount of squared response on the right.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Propagation
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

open Finset

def successes (a b r : ℝ) (f : ℕ → ℝ) (x y : ℝ) (n m : ℕ) : ℝ :=
  ∑ i ∈ range m, if deficit a r (n+i) ≤ x ∨
    y ≤ deficit b (f (n+i)) (n+i) then 1 else 0

theorem successes_full {f : ℕ → ℝ} (h : ∀ j ≥ n, deficit a r j ≤ x) :
    successes a b r f x y n m = m := by
  unfold successes
  rw [sum_congr (s₂ := range m) (g := fun _ => (1:ℝ)) rfl
    (fun i _ => ite_eq_left (.inl (h _ (by omega))))]
  simp

theorem successes_cost {f : ℕ → ℝ} (hb : 0 < b) (hf : ∀ j, f j ∈ Icc (0:ℝ) b)
    (hy : 0 < y) (h : ∀ j ≥ n, x < deficit a r j) :
    y^2 * successes a b r f x y n m ≤ m*limit b + error b := by
  have z : y^2 * successes a b r f x y n m ≤
      ∑ i ∈ range m, (total b (n+i+1)-total b (n+i)) := by
    rw [successes,Finset.mul_sum]
    apply sum_le_sum
    intro i _
    apply le_trans _ (deficit_sq hb (hf (n+i)).1 (hf (n+i)).2 (n+i))
    split_ifs with hd
    · rw [mul_one]
      exact pow_le_pow_left₀ hy.le (hd.resolve_left ((h _ (by omega)).not_ge)) _
    rw [mul_zero];exact sq_nonneg _
  have w := sum_range_sub (fun i => total b (n+i)) m
  simp only [← Nat.add_assoc,Nat.add_zero] at w
  rw [w] at z
  linarith only [z,(abs_le.mp (block_error hb n m)).2]

theorem successes_sparse {f : ℕ → ℝ} (hb : 0 < b) (hf : ∀ j, f j ∈ Icc (0:ℝ) b)
    (hy : 0 < y) (hl : limit b < y^2*c)
    (h : ∀ᶠ j : ℕ in atTop, x < deficit a r j) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, successes a b r f x y n m < m*c := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  obtain ⟨j,hj⟩ := exists_nat_gt (error b / (y^2*c-limit b))
  have hp := sub_pos.mpr hl
  refine ⟨max k j,fun n hn m hm => ?_⟩
  have hm' : (j:ℝ) ≤ m := Nat.cast_le.mpr (le_trans (le_max_right _ _) hm)
  have he := (div_lt_iff₀ hp).mp (hj.trans_le hm')
  have hc := successes_cost (x := x) (a := a) (r := r) (n := n) (m := m) hb hf hy
    (fun i hi => hk i (by omega))
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < y^2)).mp
  linarith only [hc,he]

end
end Theory.KitaevCut.Propagation
