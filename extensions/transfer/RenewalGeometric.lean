import RenewalResidualData

/-!
# A summable kernel for a change in length

For a fixed input length there are at most two output lengths at
any given distance. The same counting applies to the rows.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Transfer
open Finset Galerkin
noncomputable section

variable {a K : ℝ}

theorem step_dist (m n : ℕ) : stepSize m n = 1+(Nat.dist m n : ℝ) := by
  unfold stepSize
  rcases le_total m n with h|h
  · have hh : (m:ℝ) ≤ n := by exact_mod_cast h
    rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (by linarith : (m:ℝ)-n ≤ 0)]
    ring
  · have hh : (n:ℝ) ≤ m := by exact_mod_cast h
    rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg (by linarith : 0 ≤ (m:ℝ)-n)]

theorem two_sides {f : ℕ → ℝ} (hn : ∀ n, 0 ≤ f n) (hf : Summable f)
    (m : ℕ) (S : Finset ℕ) : ∑ n ∈ S, f (Nat.dist m n) ≤ 2 * ∑' n, f n := by
  have hh (T : Finset ℕ) (hi : Set.InjOn (Nat.dist m) T) :
      ∑ n ∈ T, f (Nat.dist m n) ≤ ∑' n, f n := by
    rw [← Finset.sum_image hi]
    exact hf.sum_le_tsum _ (fun i _ => hn i)
  rw [← sum_filter_add_sum_filter_not S (fun n => m ≤ n),two_mul]
  apply add_le_add
  · apply hh
    intro i hi j hj
    have ha := (mem_filter.mp hi).2
    have hb := (mem_filter.mp hj).2
    rw [Nat.dist_eq_sub_of_le ha, Nat.dist_eq_sub_of_le hb]
    omega
  · apply hh
    intro i hi j hj
    have ha := le_of_not_ge (mem_filter.mp hi).2
    have hb := le_of_not_ge (mem_filter.mp hj).2
    rw [Nat.dist_eq_sub_of_le_right ha, Nat.dist_eq_sub_of_le_right hb]
    omega

def kernel (a K : ℝ) : Table := fun m n => K*a^(Nat.dist m n)

theorem positive (ha : 0 ≤ a) (hk : 0 ≤ K) (m n : ℕ) : 0 ≤ kernel a K m n :=
  mul_nonneg hk (pow_nonneg ha _)

theorem moment (ha : 0 ≤ a) (hb : a < 1) (hk : 0 ≤ K) :
    ∃ D, Sums D (fun m n => kernel a K m n * stepSize m n) := by
  let f (n : ℕ) := K*(a^n+(n:ℝ)*a^n)
  have hf : Summable f := by
    have ht : ‖a‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg ha]
    have hn := summable_pow_mul_geometric_of_norm_lt_one 1 ht
    simp only [pow_one] at hn
    exact ((summable_geometric_of_lt_one ha hb).add hn).mul_left _
  have he (m n : ℕ) : kernel a K m n*stepSize m n = f (Nat.dist m n) := by
    rw [step_dist]
    unfold f kernel
    ring
  have hn (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  refine ⟨2 * ∑' n, f n, fun m n => (he m n).symm ▸ hn _, fun m S => ?_, fun n S => ?_⟩
  · simp only [he]
    exact two_sides hn hf _ _
  · simp only [he]
    simpa only [Nat.dist_comm n] using two_sides hn hf n S

end
end Theory.KitaevCut.Renewal.Transfer
