import Wide047
import H126TriGood

/-! Bounds from a hard endpoint with a 28-dimensional compressed space. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Lift
open Finset Matrix Window Cert
noncomputable section

variable {a b h d l r m : ℝ} {n N : ℕ}

theorem scale126 :
    Estimate (63/500) (2711113152660/17592186044416) (1157242711/17592186044416) := by
  intro n hn v
  rcases eq_or_lt_of_le hn with rfl | h
  · have c := estimate120 6 le_rfl v
    have diff := charge_difference (by norm_num : (0:ℝ) < 3/25) (by norm_num : (0:ℝ) < 63/500) 6 v
    have sq := dot_self_nonneg (D (3/25) 6 *ᵥ v - (11/10:ℝ) • (D (63/500) 6 *ᵥ v))
    rw [q, sub_mulVec] at diff
    rw [q] at c ⊢
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at sq diff
    push_cast at c diff ⊢
    linarith only [c, diff, sq, dot_self_nonneg v]
  · exact from_seven H126Tri_good (by decide +kernel) (by norm_num)
      (by rw [RawH.ε, show H126Tri.u = 63 by decide +kernel, show H126Tri.q = 125 by decide +kernel]
          norm_num)
      (by rw [show H126Tri.d0 = 1157242711 by decide +kernel]; norm_num)
      (by rw [show H126Tri.c' = -2709955909949 by decide +kernel]; norm_num) h v

/-- Use a square with coefficient 8. A single scalar check at radius m
suffices on either side of a. -/
theorem Estimate.radius (est : Estimate a h d) (ha : 0 < a) (hd : 0 ≤ d)
    (hb : 0 < b) (high : b ≤ r) (near : |a-b| ≤ m) (lo : 6 ≤ n) (hi : n+1 ≤ N)
    (margin : r^3/2 + (8/7) * (N:ℝ) * m^2 ≤ h - d*((N:ℝ)-7))
    (v : Cube n → ℝ) : b^3/16 * (v ⬝ᵥ v) ≤ q (D b n) v := by
  have vn := dot_self_nonneg v
  have count : (n:ℝ)+1 ≤ N := by exact_mod_cast hi
  have base : b^3/2 + (8/7) * (N:ℝ) * m^2 ≤ h - d*((n:ℝ)-6) := by
    linarith only [margin, pow_le_pow_left₀ hb.le high 3, mul_le_mul_of_nonneg_left count hd]
  have c := (mul_le_mul_of_nonneg_right base vn).trans (est n lo v)
  have diff : q (D a n - D b n) v ≤ (N:ℝ) * m^2 * (v ⬝ᵥ v) := by
    rw [charge_difference ha hb, ←sq_abs (a-b)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul count
      (pow_le_pow_left₀ (abs_nonneg _) near 2) (sq_nonneg _) (by positivity)) vn
  have sq := dot_self_nonneg (D a n *ᵥ v - (8:ℝ) • (D b n *ᵥ v))
  rw [q, sub_mulVec] at diff
  rw [q] at c ⊢
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at sq diff
  linarith only [c, diff, sq]

theorem square2227 (hl : 6217/50000 ≤ b) (hu : b ≤ 6383/50000)
    (hn : n+1 ≤ 2227) (v : Cube n → ℝ) :
    b^3/16 * (v ⬝ᵥ v) ≤ q (D b n) v := by
  by_cases hk : 6 ≤ n
  · have near : |63/500-b| ≤ 83/50000 := by rw [abs_le]; constructor <;> linarith
    exact scale126.radius (by norm_num) (by norm_num) (by linarith) hu near hk hn (by norm_num) v
  · exact square755 (by linarith) (by linarith) (by omega) v

theorem strict_of_scale_tail
    (tail : ∀ n : ℕ, 2228 ≤ n+1 → ∀ v : Cube n → ℝ,
      (6383/50000)^3/16 * (v ⬝ᵥ v) ≤ q (D (6383/50000) n) v) :
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Set.Icc 0 (1/2 : ℝ) ∧ KitaevLimit.densityE α = 0} p ∧
      p ≤ 50000/106383 ∧ p < 47/100 := by
  apply strict_of_wide_tail
  intro k _ v
  by_cases hk : k+1 ≤ 2227
  · exact square2227 (by norm_num) le_rfl hk v
  · exact tail k (by omega) v

end
end Theory.KitaevCut.Count.Lift

#audit_theorem Theory.KitaevCut.Count.Lift.scale126
#audit_theorem Theory.KitaevCut.Count.Lift.Estimate.radius
#audit_theorem Theory.KitaevCut.Count.Lift.square2227
#audit_theorem Theory.KitaevCut.Count.Lift.strict_of_scale_tail
