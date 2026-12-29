import Kitaev.Cut.Base

/-! The change in the norm of a vector of indicators pays for part
of the change in the angle. Both counts may be zero. -/
set_option autoImplicit false
namespace Theory.KitaevCut
open Finset

private theorem unit_pay {s u a : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (h : s^2 ≤ u^2*a) :
    0 ≤ s / √a ∧ s / √a ≤ u ∧ s / √a * √a = s := by
  refine ⟨div_nonneg hs (Real.sqrt_nonneg _), ?_⟩
  rcases ha.eq_or_lt with q|q
  · subst a
    have : s = 0 := by nlinarith
    simp [this, hu]
  have p := Real.sqrt_pos.mpr q
  refine ⟨(div_le_iff₀ p).mpr ?_, div_mul_cancel₀ _ p.ne'⟩
  apply (sq_le_sq₀ hs (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt ha]
  exact h

/-- Exact radial correction for normalized indicator vectors, also at zero. -/
theorem indicator_bound {I : Type} [Fintype I] {a b : I → ℝ}
    (ha : ∀ i, a i = 0 ∨ a i = 1) (hb : ∀ i, b i = 0 ∨ b i = 1)
    {s t u v : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (sa : s^2 ≤ u^2*(∑ i, a i)) (tb : t^2 ≤ v^2*(∑ i, b i)) :
    ∑ i, (s*(a i / √(∑ j, a j)) - t*(b i / √(∑ j, b j)))^2 ≤
      (s-t)^2 + u*v*((∑ i, |a i-b i|) - (√(∑ i, a i) - √(∑ i, b i))^2) := by
  set A := ∑ i, a i
  set B := ∑ i, b i
  have A0 : 0 ≤ A := sum_nonneg fun i _ => by rcases ha i with h|h <;> simp [h]
  have B0 : 0 ≤ B := sum_nonneg fun i _ => by rcases hb i with h|h <;> simp [h]
  obtain ⟨aa,au,as⟩ := unit_pay A0 hs hu sa
  obtain ⟨bb,bv,bt⟩ := unit_pay B0 ht hv tb
  set r := s / √A
  set w := t / √B
  have sa2 := Real.sq_sqrt A0
  have sb2 := Real.sq_sqrt B0
  have d : |A-B| ≤ ∑ i, |a i-b i| := by
    rw [show A-B = ∑ i, (a i-b i) by rw [sum_sub_distrib]]
    exact abs_sum_le_sum_abs _ _
  have d0 : (√A-√B)^2 ≤ ∑ i, |a i-b i| := by
    refine le_trans ?_ d
    rcases le_total (√A) (√B) with h | h
    · refine le_trans ?_ (neg_le_abs (A-B))
      nlinarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg A)]
    · refine le_trans ?_ (le_abs_self (A-B))
      nlinarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg B)]
  have point : ∀ i, (s*(a i / √A)-t*(b i / √B))^2 =
      (r^2-r*w)*a i + (w^2-r*w)*b i + r*w*|a i-b i| := by
    intro i
    rw [show s*(a i / √A) = r*a i by unfold r; ring,
        show t*(b i / √B) = w*b i by unfold w; ring]
    rcases ha i with h|h <;> rcases hb i with k|k <;> norm_num [h,k]; ring
  rw [sum_congr rfl (fun i _ => point i), sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum]
  refine le_trans (le_of_eq ?_) (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul au bv bb hu) (sub_nonneg.mpr d0)) ((s-t)^2))
  change (r^2-r*w)*A + (w^2-r*w)*B + _ = _
  rw [← as, ← bt]
  ring_nf
  simp only [sa2,sb2]
  ring

/-- Convert the two one-count tests to a bound for any single flip. -/
theorem normalization_gain {a b n ρ p q u v : ℝ}
    (hn : 0 < n) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : |a*n-b*n| ≤ ρ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ca : 11/25*p^2*(4*(a*n)+ρ) ≤ u^2*n^2)
    (cb : 11/25*q^2*(4*(b*n)+ρ) ≤ v^2*n^2) :
    11/25*(p*q)*(a-b)^2 ≤ u*v*(√(a*n)-√(b*n))^2 := by
  have hρ := (abs_nonneg _).trans hd
  have A := mul_nonneg ha hn.le
  have B := mul_nonneg hb hn.le
  set x := a*n
  set y := b*n
  have h : (√x+√y)^2 ≤ 2*(x+y) := by
    nlinarith [Real.sq_sqrt A, Real.sq_sqrt B, sq_nonneg (√x-√y)]
  have d : (2*(x+y))^2 ≤ (4*x+ρ)*(4*y+ρ) := by
    have s : |x-y| ≤ x+y := abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
    have r := mul_le_mul hd s (abs_nonneg _) hρ
    rw [← pow_two, sq_abs] at r
    nlinarith [sq_nonneg ρ]
  have c : 11/25*(p*q)*(√x+√y)^2 ≤ u*v*n^2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (sq_nonneg _) h 2).trans d)
      (sq_nonneg _)).trans ?_
    convert mul_le_mul ca cb (by positivity) (by positivity) using 1 <;> ring
  have eq : (√x+√y)^2*(√x-√y)^2 = (a-b)^2*n^2 := by
    rw [← mul_pow, ← mul_pow, ← sq_sub_sq, Real.sq_sqrt A, Real.sq_sqrt B, sub_mul]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hn)
  have r := mul_le_mul_of_nonneg_right c (sq_nonneg (√x-√y))
  rw [mul_assoc, eq] at r
  convert r using 1 <;> ring

end Theory.KitaevCut
