import Scale047
import Quartic

/-! The fourth-order criterion through 2242 sites. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Lift
open Finset Matrix Window Cert
noncomputable section

variable {a b h d m : ℝ} {n N : ℕ}

/-- Use a square with coefficient 15. A single scalar check at radius m
suffices on either side of a. -/
theorem Estimate.quartic (est : Estimate a h d) (ha : 0 < a) (hd : 0 ≤ d)
    (hb : 0 < b) (near : |a-b| ≤ m) (lo : 6 ≤ n) (hi : n+1 ≤ N)
    (margin : 15/33000 + (15/14) * (N:ℝ) * m^2 ≤ h - d*((N:ℝ)-7))
    (v : Cube n → ℝ) : 1/33000 * (v ⬝ᵥ v) ≤ q (D b n) v := by
  have vn := dot_self_nonneg v
  have count : (n:ℝ)+1 ≤ N := by exact_mod_cast hi
  have base : 15/33000 + (15/14) * (N:ℝ) * m^2 ≤ h - d*((n:ℝ)-6) := by
    linarith only [margin, mul_le_mul_of_nonneg_left count hd]
  have c := (mul_le_mul_of_nonneg_right base vn).trans (est n lo v)
  have diff : q (D a n - D b n) v ≤ (N:ℝ) * m^2 * (v ⬝ᵥ v) := by
    rw [charge_difference ha hb, ←sq_abs (a-b)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul count
      (pow_le_pow_left₀ (abs_nonneg _) near 2) (sq_nonneg _) (by positivity)) vn
  have sq := dot_self_nonneg (D a n *ᵥ v - (15:ℝ) • (D b n *ᵥ v))
  rw [q, sub_mulVec] at diff
  rw [q] at c ⊢
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at sq diff
  linarith only [c, diff, sq]

theorem square2242 (hl : 6217/50000 ≤ b) (hu : b ≤ 6383/50000)
    (hn : n+1 ≤ 2242) (v : Cube n → ℝ) :
    1/33000 * (v ⬝ᵥ v) ≤ q (D b n) v := by
  by_cases hk : 6 ≤ n
  · have near : |63/500-b| ≤ 83/50000 := by rw [abs_le]; constructor <;> linarith
    exact scale126.quartic (by norm_num) (by norm_num) (by linarith) near hk hn (by norm_num) v
  · have hp : (1:ℝ)/33000 ≤ b^3/16 := by
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6217/50000) hl 3]
    exact (mul_le_mul_of_nonneg_right hp (dot_self_nonneg v)).trans
      (square755 (by linarith) (by linarith) (by omega) v)

theorem strict_of_quartic_tail
    (tail : ∀ n : ℕ, 2243 ≤ n+1 → ∀ v : Cube n → ℝ,
      1/33000 * (v ⬝ᵥ v) ≤ q (D (6383/50000) n) v) :
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Set.Icc 0 (1/2 : ℝ) ∧ KitaevLimit.densityE α = 0} p ∧
      p ≤ 50000/106383 ∧ p < 47/100 := by
  obtain ⟨_,_,_,p,hp,_⟩ := bracket
  have zero : KitaevLimit.densityE (50000/106383) = 0 := by
    apply density_zero_quartic (κ := 1/33000) (by norm_num) (by norm_num) (by norm_num)
    rw [show (1-2*(50000/106383:ℝ))/(50000/106383) = 6383/50000 by norm_num]
    intro k v
    by_cases hk : k+1 ≤ 2242
    · exact square2242 (by norm_num) le_rfl hk v
    · exact tail k (by omega) v
  have up : p ≤ 50000/106383 := hp.2 ⟨⟨by norm_num, by norm_num⟩,zero⟩
  exact ⟨p, hp, up, up.trans_lt (by norm_num)⟩

end
end Theory.KitaevCut.Count.Lift

#audit_theorem Theory.KitaevCut.crossing_quartic
#audit_theorem Theory.KitaevCut.step_sign_quartic
#audit_theorem Theory.KitaevCut.ground_sign_quartic
#audit_theorem Theory.KitaevCut.density_zero_quartic
#audit_theorem Theory.KitaevCut.Count.Lift.Estimate.quartic
#audit_theorem Theory.KitaevCut.Count.Lift.square2242
#audit_theorem Theory.KitaevCut.Count.Lift.strict_of_quartic_tail
