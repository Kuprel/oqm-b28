import PathGapTerms

/-!
# Uniform bounds at a zero of the density and at arbitrary couplings
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.PathGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l rN : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem empty_eigen (n : ℕ) :
    kernel 0 n *ᵥ (fun _ => (1:ℝ)) = factor 0 n • (fun _ => (1:ℝ)) := by
  funext v
  rw [kernel_row,Pi.smul_apply,smul_eq_mul,mul_one]
  have he (b : Fin 2) : idle 0 b * 1 + jump 0 b * 1 = 1 := by
    unfold idle jump
    split <;> norm_num
  simp only [he]
  simp [factor]

theorem end_bounds (n k : ℕ) :
    1 ≤ mass (1/2) n k ∧ mass (1/2) n k ≤ 2^(n+3) := by
  let u := fun _ : Config n => (1:ℝ)
  have ht := factor_pos (s := 0) le_rfl n
  have hb := power_bounds (r := u) (u := u) (fun _ => zero_lt_one) (fun _ => zero_le_one)
    ⟨⟨ref n,ref_neg n⟩,zero_lt_one⟩ ht.le (kernel_nonneg le_rfl n) (kernel_symm 0 n)
    (empty_eigen n).le (empty_eigen n) k
  rw [mass,show parameter (1/2) = 0 by norm_num [parameter],paths,
    le_div_iff₀ (pow_pos ht k),one_mul,div_le_iff₀ (pow_pos ht k)]
  exact ⟨hb.1,hb.2.trans (mul_le_mul_of_nonneg_right (card_bound n) (pow_pos ht k).le)⟩

theorem term_upper (ha : α ∈ Ioc (0:ℝ) (1/2)) (hj : j ≤ steps n) :
    term n j α ≤ 2^(n+3) := by
  apply (term_le_mass ha hj).trans
  rcases ha.2.eq_or_lt with rfl|ht
  · exact (end_bounds n _).2
  have hi : α ∈ Ioo (0:ℝ) (1/2) := ⟨ha.1,ht⟩
  exact (mass_bounds hi n _).2.trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (root_nonneg hi n) (root_le_one hi n)))

theorem mass_floor (ha : α ∈ Ioc (0:ℝ) (1/2)) (hz : densityE α = 0) (n : ℕ) :
    (1/2:ℝ)^(n+3) ≤ mass α n (steps n) := by
  rcases ha.2.eq_or_lt with rfl|ht
  · exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (end_bounds n _).1
  have hi : α ∈ Ioo (0:ℝ) (1/2) := ⟨ha.1,ht⟩
  have he := Theory.KitaevBlock.Surface.ring_ceiling (Ioc_subset_Icc_self ha) hz n
  have h0 := root_nonneg hi n
  have hl := one_add_mul_le_pow (show -2 ≤ root α n - 1 by linarith) (n+3)
  rw [add_sub_cancel] at hl
  have h1 : ((n+3:ℕ):ℝ)*(root α n-1) = -2*ringE α n := by
    rw [root]
    field_simp
    ring
  rw [h1] at hl
  have hr : 1/2 ≤ root α n ^ (n+3) := by
    nlinarith only [hl,he,mul_self_le_mul_self ha.1.le ha.2]
  apply le_trans _ (mass_bounds hi n _).1
  rw [steps,sq,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) hr (n+3)

theorem four_bound (m : ℕ) : m^2+1 ≤ 4^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ 4 m]
    have hm : 2*m ≤ (m:ℕ)^2 + 1 := by
      cases m with
      | zero => norm_num
      | succ m => nlinarith
    nlinarith only [ih,hm,Nat.zero_le (m^2)]

theorem many_terms (n : ℕ) : ((steps n+1:ℕ):ℝ) * (1/8:ℝ)^(n+3) ≤ (1/2:ℝ)^(n+3) := by
  have h : ((steps n+1:ℕ):ℝ) ≤ (4:ℝ)^(n+3) := by exact_mod_cast four_bound (n+3)
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (1/8:ℝ)^(n+3))).trans
  rw [← mul_pow]
  norm_num

theorem large_term (ha : α ∈ Ioc (0:ℝ) (1/2)) (hz : densityE α = 0) (n : ℕ) :
    ∃ j ≤ steps n, (1/8:ℝ)^(n+3) ≤ term n j α := by
  by_contra! h
  have hsum : mass α n (steps n) < ∑ _ ∈ Finset.range (steps n+1), (1/8:ℝ)^(n+3) := by
    rw [mass_sum ha.1]
    exact Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
      fun j hj => h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  exact hsum.not_ge ((many_terms n).trans (mass_floor ha hz n))

end
end Theory.KitaevPauli.Ring.PathGap
