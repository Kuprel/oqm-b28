import HarnackTest

/-!
# At positive density the squared overlap has harmonic order
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Harnack
open Matrix Join Set Splice Boundary Propagation
open scoped Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}
open Filter KitaevLimit Descent

theorem harmonic_lower (ht : 0 < t) (hp : 0 < bulk t) (i : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ (n+2)*affinity t n i ^ 2 := by
  obtain ⟨x,hx,he⟩ := uniform_gap ht hp
  have l := ratio_pos ht
  refine ⟨x^2/(ratio t ^ i)^2,by positivity,?_⟩
  filter_upwards [he] with n hn
  have h := (lt_div_iff₀ ht).mp (hn t ⟨ht,le_rfl⟩)
  have g := (pow_le_pow_left₀ (mul_pos hx ht).le h.le 2).trans (affinity_ge ht n i)
  rw [div_le_iff₀ (by positivity : 0 < (ratio t ^ i)^2)]
  apply (mul_le_mul_iff_right₀ (pow_pos ht 2)).mp
  linarith only [g]

theorem limit_pos (ht : 0 < t) (hp : 0 < bulk t) : 0 < limit t :=
  lt_of_le_of_ne (sq_nonneg _) (fun h => hp.ne' ((limit_zero_iff ht).mp h.symm))

theorem signed_large (ht : 0 < t) (hp : 0 < bulk t) :
    ∀ᶠ n : ℕ in atTop, (n+2)*(limit t/2) ≤ signed t t n ^ 2 := by
  have e := limit_pos ht hp
  obtain ⟨m,hm⟩ := exists_nat_gt (4*(1+t)/limit t)
  have l := (div_lt_iff₀ e).mp hm
  filter_upwards [eventually_ge_atTop m] with n hn
  have a := (bounded_error ht (n+1)).1
  rw [total_eq ht (state_arm ht n),Nat.cast_succ] at a
  have k : (m:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  linarith only [a,l,mul_le_mul_of_nonneg_right k e.le,e]

theorem harmonic_upper (ht : 0 < t) (hp : 0 < bulk t) (i : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (n+2)*affinity t n i ^ 2 ≤ c := by
  have e := limit_pos ht hp
  have k := ratio_pos ht
  refine ⟨(ratio t^i*t)^2/(limit t/2),by positivity,?_⟩
  filter_upwards [signed_large ht hp] with n hn
  rw [le_div_iff₀ (by positivity : 0 < limit t/2)]
  have a := (reading_le ht n i).1.trans (mul_le_mul_of_nonneg_left
    (deficit_bounds ht ht.le n).2 (pow_nonneg k.le _))
  have h := pow_le_pow_left₀ (reading_nn ht n i) a 2
  rw [affinity_eq,mul_pow] at h
  linarith only [h,mul_le_mul_of_nonneg_right hn (sq_nonneg (affinity t n i))]

theorem harmonic_order (ht : 0 < t) (hp : 0 < bulk t) (i : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (n+2)*affinity t n i ^ 2 ∈ Icc c C := by
  obtain ⟨c,hc,k⟩ := harmonic_lower ht hp i
  obtain ⟨C,hC,l⟩ := harmonic_upper ht hp i
  exact ⟨c,C,hc,hC,k.and l⟩

theorem switch (ht : 0 < t) (i : ℕ) :
    bulk t = 0 ↔ ∀ x : ℝ, 0 < x → ∀ N : ℕ, ∃ n ≥ N, (n+2)*affinity t n i^2 < x := by
  constructor
  · intro hz x hx N
    have h := (at_fixed_site ht i).mp hz
    by_contra! hh
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 2).mp
    apply Summable.of_norm_bounded_eventually (h.mul_right x⁻¹)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [Nat.cast_add,Nat.cast_ofNat]
    rw [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (n+2)),← div_eq_mul_inv]
    exact (div_le_div_iff₀ (by positivity : 0 < (n:ℝ)+2) hx).mpr (by linarith only [hh n hn])
  · intro h
    by_contra hz
    obtain ⟨c,hc,he⟩ := harmonic_lower ht
      (lt_of_le_of_ne (Propagation.nonnegative ht) (Ne.symm hz)) i
    obtain ⟨N,hN⟩ := eventually_atTop.1 he
    obtain ⟨n,hn,k⟩ := h c hc N
    exact k.not_ge (hN n hn)

end
end Theory.KitaevCut.Harnack
