import RenewalLimit

/-!
# Weighted Hilbert balls

The definition uses finite length truncations. This describes a closed
set in the product topology, so passing to a diagonal subsequence does
not lose the prescribed bound.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal
open Filter Topology Finset
noncomputable section

/-- The weighted Hilbert norm with radius r is at most K. -/
structure AtMost (r K : ℝ) (f : Series) : Prop where
  nonneg : 0 ≤ K
  bound : ∀ s : Finset ℕ, ∑ n ∈ s, (r^n * size n f)^2 ≤ K^2

namespace AtMost

variable {r s K L : ℝ} {f g : Series}

theorem weighted (h : AtMost r K f) : Weighted r f :=
  summable_of_sum_le (fun _ => sq_nonneg _) h.bound

theorem within (h : AtMost r K f) : Within r K f := by
  intro n
  have h1 := h.bound {n}
  rw [sum_singleton] at h1
  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) h.nonneg).mp (by rwa [sq_abs]))

theorem enlarge (h : AtMost r K f) (hl : K ≤ L) : AtMost r L f :=
  ⟨h.nonneg.trans hl, fun t => (h.bound t).trans (pow_le_pow_left₀ h.nonneg hl _)⟩

theorem restrict (h : AtMost r K f) (hs : 0 ≤ s) (hl : s ≤ r) : AtMost s K f := by
  refine ⟨h.nonneg, fun t => le_trans ?_ (h.bound t)⟩
  apply sum_le_sum
  intro i _
  exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hs _) (size_nonneg _ _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hl _) (size_nonneg _ _)) _

theorem zero (r : ℝ) (hk : 0 ≤ K) : AtMost r K 0 := by
  exact ⟨hk, fun t => by simp [size, sq_nonneg]⟩

theorem neg (h : AtMost r K f) : AtMost r K (-f) := by
  exact ⟨h.nonneg, fun t => by simpa only [size_neg] using h.bound t⟩

theorem add (hf : AtMost r K f) (hg : AtMost r L g) (hr : 0 ≤ r) :
    AtMost r (K+L) (f+g) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg, fun t => ?_⟩
  let U := fun n : ℕ => r^n * size n f
  let V := fun n : ℕ => r^n * size n g
  have hx : ∑ n ∈ t, U n * V n ≤ K * L :=
    (Real.sum_mul_le_sqrt_mul_sqrt t U V).trans
      (mul_le_mul (Real.sqrt_le_iff.mpr ⟨hf.nonneg, hf.bound t⟩)
        (Real.sqrt_le_iff.mpr ⟨hg.nonneg, hg.bound t⟩) (Real.sqrt_nonneg _) hf.nonneg)
  calc
    _ ≤ ∑ n ∈ t, (U n ^ 2 + V n ^ 2 + 2 * (U n * V n)) := by
      refine sum_le_sum fun n _ => ?_
      rw [show U n ^ 2 + V n ^ 2 + 2 * (U n * V n) = (U n + V n)^2 by ring]
      exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr _) (size_nonneg _ _))
        (by unfold U V; rw [← _root_.mul_add]
            exact mul_le_mul_of_nonneg_left (size_add _ _ _) (pow_nonneg hr _)) _
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum]
      have hu : ∑ n ∈ t, U n^2 ≤ K^2 := hf.bound t
      have hv : ∑ n ∈ t, V n^2 ≤ L^2 := hg.bound t
      linarith

theorem closed {F : ℕ → Series} (hF : Tendsto F atTop (𝓝 f))
    (h : ∀ j, AtMost r K (F j)) : AtMost r K f := by
  refine ⟨(h 0).nonneg, fun t => ?_⟩
  have hc : Continuous fun V : Series => ∑ n ∈ t, (r^n * size n V)^2 := by
    exact continuous_finsetSum _ fun n _ =>
      (continuous_const.mul (continuous_size n)).pow 2
  apply le_of_tendsto ((hc.tendsto f).comp hF)
  exact Eventually.of_forall fun j => (h j).bound t

theorem coeff (h : AtMost r K f) (hr : 1 < r) (w : Word) : |f w| ≤ K :=
  (coeff_bound f w).trans ((le_mul_of_one_le_left (size_nonneg _ _)
    (one_le_pow₀ hr.le)).trans (h.within _))

theorem small {F : ℕ → Series} {c : ℕ → ℝ} {a : ℕ → ℝ} (hr : 1 < r)
    (h : ∀ j, AtMost (a j) (c j) (F j)) (ha : ∀ j, r ≤ a j)
    (hc : Tendsto c atTop (𝓝 0)) : Tendsto F atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro w
  change Tendsto (fun j => F j w) atTop (𝓝 0)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ hc
  exact fun j => by rw [Real.norm_eq_abs]; exact (h j).coeff (hr.trans_le (ha j)) w

end AtMost
end
end Theory.KitaevCut.Renewal
