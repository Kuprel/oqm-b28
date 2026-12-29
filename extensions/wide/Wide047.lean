import Long047
import W100K64Good
import H122AGood

/-! The eight-bit certificate, and a common lower bound through 755 sites. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Lift
open Finset Matrix Window Cert
noncomputable section

variable {a b h d l r : ℝ} {n N : ℕ}

theorem mid100 :
    Estimate (1/10) (80849184527/274877906944) (2677142199/17592186044416) :=
  estimate_of_raw W100K64_good
    (by rw [show W100K64.liftNum.e = 1/10 by decide +kernel]; norm_num)
    (by rw [show W100K64.liftNum.d = 2677142199/17592186044416 by decide +kernel]; norm_num)
    (by rw [show W100K64.liftNum.q = -80849184527/274877906944 by decide +kernel]; norm_num)
    (by norm_num)

/-- The matrices start at seven free bits. Translate the resulting affine estimate
by one site for use with the six-bit estimates. -/
theorem from_seven {w : RawH} (hw : w.Good) (h₆ : w.h = 6) (ha : 0 < a)
    (eq₁ : w.ε = a) (eq₂ : (w.d0:ℝ)/2^44 = d) (eq₃ : -(w.c':ℝ)/2^44 = h-d)
    (hn : 7 ≤ n) (v : Cube n → ℝ) :
    (h - d*((n:ℝ)-6)) * (v ⬝ᵥ v) ≤ q (D a n) v := by
  refine low_of_chain ha (fun ψ _ => ?_) v
  have low := (RawH.packed hw).unfold.low (by omega) (show w.h+1 ≤ n by omega) (ext ψ)
  rw [h₆] at low
  rw [eq₁, eq₂, ← neg_div, eq₃] at low
  rw [E_ext, sum_ext', mul_sum]
  push_cast at low
  convert low using 2
  ring

theorem wide122 :
    Estimate (61/500) (2927259195817/17592186044416) (1627380625/8796093022208) := by
  intro n hn v
  rcases eq_or_lt_of_le hn with rfl | h
  · have c := estimate120 6 le_rfl v
    have diff := charge_difference (by norm_num : (0:ℝ) < 3/25) (by norm_num : (0:ℝ) < 61/500) 6 v
    have sq := dot_self_nonneg (D (3/25) 6 *ᵥ v - (11/10:ℝ) • (D (61/500) 6 *ᵥ v))
    rw [q, sub_mulVec] at diff
    rw [q] at c ⊢
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at sq diff
    push_cast at c diff ⊢
    linarith only [c, diff, sq, dot_self_nonneg v]
  · exact from_seven H122A_good (by decide +kernel) (by norm_num)
      (by rw [RawH.ε, show H122A.u = 61 by decide +kernel, show H122A.q = 125 by decide +kernel]; norm_num)
      (by rw [show H122A.d0 = 3254761250 by decide +kernel]; norm_num)
      (by rw [show H122A.c' = -2924004434567 by decide +kernel]; norm_num) h v

/-- The earlier estimates cover the left endpoint of the final interval. -/
theorem bridge772 (hn : n+1 ≤ 772) : 117/1000 < firstRoot n := by
  have t : 47/500 < firstRoot 771 :=
    finite_first (k := 771) (by decide) le_rfl (by norm_num) (by norm_num)
  have u : 14/125 < firstRoot 771 :=
    advance (by norm_num) (by decide) mid100 t (by norm_num) (by norm_num)
  have v : 117/1000 < firstRoot 771 :=
    advance (by norm_num) (by decide) estimate110 u (by norm_num) (by norm_num)
  exact v.trans_le (firstRoot_strictAnti.antitone (by omega : n ≤ 771))

theorem wide_first {k : ℕ} (lo : 6 ≤ k) (hi : k+1 ≤ 772) (hn : n ≤ k)
    (small : ((k:ℝ)+1)*((b-61/500)^2 + 1627380625/8796093022208) <
      2927259195817/17592186044416 + 7*(1627380625/8796093022208)) : b < firstRoot n := by
  apply lt_of_lt_of_le _ (firstRoot_strictAnti.antitone hn)
  apply advance (by norm_num) lo wide122 (bridge772 hi) _ small
  have bound : (k:ℝ)+1 ≤ 772 := by exact_mod_cast hi
  linarith only [bound]

theorem sizes_wide :
    (∀ n : ℕ, n+1 ≤ 772 → 12767/100000 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 758 → 16/125 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 673 → 13/100 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 580 → 62/469 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 270 → 1/7 < firstRoot n) := by
  exact ⟨fun _ _ => wide_first (k := 771) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => wide_first (k := 757) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => wide_first (k := 672) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => wide_first (k := 579) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => wide_first (k := 269) (by decide) (by decide) (by omega) (by norm_num)⟩

/-- Transfer to either side of the center, with the same weight 16 on the square. -/
theorem Estimate.rectangle (est : Estimate a h d) (ha : 0 < a) (hd : 0 ≤ d)
    (hl : 0 < l) (left : l ≤ b) (right : b ≤ r) (lo : 6 ≤ n) (hi : n+1 ≤ N)
    (m₁ : r^3 + (16/15) * (N:ℝ) * (l-a)^2 ≤ h - d*((N:ℝ)-7))
    (m₂ : r^3 + (16/15) * (N:ℝ) * (r-a)^2 ≤ h - d*((N:ℝ)-7))
    (v : Cube n → ℝ) : b^3/16 * (v ⬝ᵥ v) ≤ q (D b n) v := by
  rcases le_total a b with ab | ab
  · exact est.square ha hd ab right lo hi m₂ v
  have hb := hl.trans_le left
  have vn := dot_self_nonneg v
  have count : (n:ℝ)+1 ≤ N := by exact_mod_cast hi
  have base : b^3 + (16/15) * (N:ℝ) * (l-a)^2 ≤ h - d*((n:ℝ)-6) := by
    linarith only [m₁, pow_le_pow_left₀ hb.le right 3, mul_le_mul_of_nonneg_left count hd]
  have c := (mul_le_mul_of_nonneg_right base vn).trans (est n lo v)
  have diff : q (D a n - D b n) v ≤ (N:ℝ) * (l-a)^2 * (v ⬝ᵥ v) := by
    rw [charge_difference ha hb, sub_sq_comm l a]
    exact mul_le_mul_of_nonneg_right (mul_le_mul count
      (pow_le_pow_left₀ (sub_nonneg.mpr ab) (by linarith) 2) (sq_nonneg _) (by positivity)) vn
  have sq := dot_self_nonneg (D a n *ᵥ v - (16:ℝ) • (D b n *ᵥ v))
  rw [q, sub_mulVec] at diff
  rw [q] at c ⊢
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at sq diff
  linarith only [c, diff, sq]

theorem square755 (hl : 1/20 ≤ b) (hu : b ≤ 12767/100000)
    (hn : n+1 ≤ 755) (v : Cube n → ℝ) :
    b^3/16 * (v ⬝ᵥ v) ≤ q (D b n) v := by
  have hb : 0 < b := by linarith
  by_cases hk : 6 ≤ n
  · have small : Estimate (9/125) (247781/524288) (1643843699/17592186044416) :=
      fun _ h => hard_square h
    rcases le_total b (47/500) with h | h
    · exact small.rectangle (by norm_num) (by norm_num) (by norm_num) hl h hk hn
        (by norm_num) (by norm_num) v
    rcases le_total b (14/125) with h' | h'
    · exact mid100.rectangle (by norm_num) (by norm_num) (by norm_num) h h' hk hn
        (by norm_num) (by norm_num) v
    rcases le_total b (117/1000) with h'' | h''
    · exact estimate110.rectangle (by norm_num) (by norm_num) (by norm_num) h' h'' hk hn
        (by norm_num) (by norm_num) v
    exact wide122.rectangle (by norm_num) (by norm_num) (by norm_num) h'' hu hk hn
      (by norm_num) (by norm_num) v
  · have bound : (n:ℝ)+1 ≤ 6 := by exact_mod_cast (by omega : n+1 ≤ 6)
    have first : b^3/16 ≤ (1-b)*(1-((n:ℝ)+1)*b) := by
      have last := (mul_le_mul_of_nonneg_right bound hb.le).trans
        (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 6))
      have tmp := mul_le_mul (show 1-12767/100000 ≤ 1-b by linarith)
        (show 1-6*(12767/100000) ≤ 1-((n:ℝ)+1)*b by linarith) (by norm_num) (by linarith)
      linarith only [pow_le_pow_left₀ hb.le hu 3, tmp]
    exact (mul_le_mul_of_nonneg_right first (dot_self_nonneg v)).trans (short_lower hb n v)

theorem strict_of_wide_tail
    (tail : ∀ n : ℕ, 756 ≤ n+1 → ∀ v : Cube n → ℝ,
      (6383/50000)^3/16 * (v ⬝ᵥ v) ≤ q (D (6383/50000) n) v) :
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Set.Icc 0 (1/2 : ℝ) ∧ KitaevLimit.densityE α = 0} p ∧
      p ≤ 50000/106383 ∧ p < 47/100 := by
  apply strict_of_long_tail
  intro k _ v
  by_cases hk : k+1 ≤ 755
  · exact square755 (by norm_num) (by norm_num) hk v
  · exact tail k (by omega) v

end
end Theory.KitaevCut.Count.Lift

#audit_theorem Theory.KitaevCut.Count.Lift.mid100
#audit_theorem Theory.KitaevCut.Count.Lift.from_seven
#audit_theorem Theory.KitaevCut.Count.Lift.wide122
#audit_theorem Theory.KitaevCut.Count.Lift.bridge772
#audit_theorem Theory.KitaevCut.Count.Lift.sizes_wide
#audit_theorem Theory.KitaevCut.Count.Lift.Estimate.rectangle
#audit_theorem Theory.KitaevCut.Count.Lift.square755
#audit_theorem Theory.KitaevCut.Count.Lift.strict_of_wide_tail
