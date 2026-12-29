import Finite047
import W120K128Good

/-! Lower bounds for the charge square and for the first zero of the determinant.
The hard end inequality here works at any depth, independently of the block tables. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Lift
open Finset Matrix Window Cert
noncomputable section

variable {a h d b r : ℝ} {n N : ℕ}

theorem estimate_of_raw {w : RawW} (hw : w.Good)
    (eq₁ : (w.liftNum.e:ℝ) = a) (eq₂ : (w.liftNum.d:ℝ) = d)
    (eq₃ : (w.liftNum.q:ℝ) = -h) (ha : 0 < a) : Estimate a h d := by
  have e1 : ((w.liftNum.e : ℚ):ℝ) = w.ε := by simp only [RawW.liftNum, RawW.ε]; push_cast; rfl
  have e2 : ((w.liftNum.d : ℚ):ℝ) = w.d0/2^44 := by simp only [RawW.liftNum]; push_cast; rfl
  have e3 : ((w.liftNum.q : ℚ):ℝ) = w.c'/2^44 := by simp only [RawW.liftNum]; push_cast; rfl
  intro n hn v
  refine low_of_chain ha (fun ψ _ => ?_) v
  have low := (RawW.small hw).hardC.low (by decide) hn (ext ψ)
  rw [← e1, ← e2, ← e3, eq₁, eq₂, eq₃] at low
  rw [E_ext, sum_ext', mul_sum]
  push_cast at low
  convert low using 2
  ring

/-- One scalar inequality at the longest chain and the right endpoint
suffices for the entire rectangle. -/
theorem Estimate.square (est : Estimate a h d) (ha : 0 < a) (hd : 0 ≤ d)
    (left : a ≤ b) (right : b ≤ r) (lo : 6 ≤ n) (hi : n+1 ≤ N)
    (margin : r^3 + (16/15) * (N:ℝ) * (r-a)^2 ≤ h - d*((N:ℝ)-7))
    (v : Cube n → ℝ) : b^3/16 * (v ⬝ᵥ v) ≤ q (D b n) v := by
  have hb := lt_of_lt_of_le ha left
  have vn := dot_self_nonneg v
  have count : (n:ℝ)+1 ≤ N := by exact_mod_cast hi
  have base : b^3 + (16/15) * (N:ℝ) * (r-a)^2 ≤ h - d*((n:ℝ)-6) := by
    linarith only [margin, pow_le_pow_left₀ hb.le right 3,
      mul_le_mul_of_nonneg_left count hd]
  have c := (mul_le_mul_of_nonneg_right base vn).trans (est n lo v)
  have diff : q (D a n - D b n) v ≤ (N:ℝ) * (r-a)^2 * (v ⬝ᵥ v) := by
    rw [charge_difference ha hb, sub_sq_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul count
      (pow_le_pow_left₀ (sub_nonneg.mpr left) (by linarith) 2) (sq_nonneg _) (by positivity)) vn
  have sq := dot_self_nonneg (D a n *ᵥ v - (16:ℝ) • (D b n *ᵥ v))
  rw [q, sub_mulVec] at diff
  rw [q] at c ⊢
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at sq diff
  linarith only [c, diff, sq]

theorem Estimate.exclude (est : Estimate a h d) (ha : 0 < a)
    (lo : 6 ≤ N) (hi : n ≤ N) (start : a < firstRoot N)
    (small : ((N:ℝ)+1)*((b-a)^2 + d) < h + 7*d) : b < firstRoot n := by
  apply lt_of_lt_of_le _ (firstRoot_strictAnti.antitone hi)
  apply advance ha lo est start _ small
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
    (by positivity)) small

theorem long120 :
    Estimate (3/25) (1623583769501/8796093022208) (4935499839/17592186044416) :=
  estimate_of_raw W120K128_good
    (by rw [show W120K128.liftNum.e = 3/25 by decide +kernel]; norm_num)
    (by rw [show W120K128.liftNum.d = 4935499839/17592186044416 by decide +kernel]; norm_num)
    (by rw [show W120K128.liftNum.q = -1623583769501/8796093022208 by decide +kernel]; norm_num)
    (by norm_num)

theorem sizes_long :
    (∀ n : ℕ, n+1 ≤ 549 → 12769/100000 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 541 → 16/125 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 490 → 13/100 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 434 → 62/469 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 232 → 1/7 < firstRoot n) := by
  have center : ∀ k : ℕ, k+1 ≤ 615 → 3/25 < firstRoot k :=
    fun _ hk => lt_trans (by norm_num) (bridge615 hk)
  exact ⟨fun _ _ => long120.exclude (by norm_num) (by decide) (by omega) (center 548 (by decide)) (by norm_num),
    fun _ _ => long120.exclude (by norm_num) (by decide) (by omega) (center 540 (by decide)) (by norm_num),
    fun _ _ => long120.exclude (by norm_num) (by decide) (by omega) (center 489 (by decide)) (by norm_num),
    fun _ _ => long120.exclude (by norm_num) (by decide) (by omega) (center 433 (by decide)) (by norm_num),
    fun _ _ => long120.exclude (by norm_num) (by decide) (by omega) (center 231 (by decide)) (by norm_num)⟩

theorem square537 (hl : 3/25 ≤ b) (hu : b ≤ 6383/50000)
    (hn : n+1 ≤ 537) (v : Cube n → ℝ) :
    b^3/16 * (v ⬝ᵥ v) ≤ q (D b n) v := by
  by_cases hk : 6 ≤ n
  · exact long120.square (by norm_num) (by norm_num) hl hu hk hn (by norm_num) v
  · exact square502 hl hu (by omega) v

theorem strict_of_long_tail
    (tail : ∀ n : ℕ, 538 ≤ n+1 → ∀ v : Cube n → ℝ,
      (6383/50000)^3/16 * (v ⬝ᵥ v) ≤ q (D (6383/50000) n) v) :
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Set.Icc 0 (1/2 : ℝ) ∧ KitaevLimit.densityE α = 0} p ∧
      p ≤ 50000/106383 ∧ p < 47/100 := by
  apply strict_of_tail
  intro k _ v
  by_cases hk : k+1 ≤ 537
  · exact square537 (by norm_num) le_rfl hk v
  · exact tail k (by omega) v

end
end Theory.KitaevCut.Count.Lift

#audit_theorem Theory.KitaevCut.Count.Lift.estimate_of_raw
#audit_theorem Theory.KitaevCut.Count.Lift.Estimate.square
#audit_theorem Theory.KitaevCut.Count.Lift.Estimate.exclude
#audit_theorem Theory.KitaevCut.Count.Lift.long120
#audit_theorem Theory.KitaevCut.Count.Lift.sizes_long
#audit_theorem Theory.KitaevCut.Count.Lift.square537
#audit_theorem Theory.KitaevCut.Count.Lift.strict_of_long_tail
