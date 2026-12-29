import Large047
import Quartic
import H126DeepGood

/-! First determinant roots with 256 compression levels. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Lift
open Finset Matrix Window Cert
noncomputable section

variable {a b h d l r m : ℝ} {n N : ℕ}

theorem reach126 :
    Estimate (63/500) (2683552834863/17592186044416) (1036484227/17592186044416) := by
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
  · exact from_seven H126Deep_good (by decide +kernel) (by norm_num)
      (by rw [RawH.ε, show H126Deep.u = 63 by decide +kernel, show H126Deep.q = 125 by decide +kernel]
          norm_num)
      (by rw [show H126Deep.d0 = 1036484227 by decide +kernel]; norm_num)
      (by rw [show H126Deep.c' = -2682516350636 by decide +kernel]; norm_num) h v

theorem reach122 (hn : n+1 ≤ 2480) : 61/500 < firstRoot n := by
  have initial : 39/500 < firstRoot 2479 :=
    Band.limit_lower.trans_lt (rootLimit_lt 2479)
  have a : 17/200 < firstRoot 2479 :=
    advance (by norm_num) (by decide) bridge78 initial (by norm_num) (by norm_num)
  have b : 1/10 < firstRoot 2479 :=
    advance (by norm_num) (by decide) bridge92 a (by norm_num) (by norm_num)
  have c : 109/1000 < firstRoot 2479 :=
    advance (by norm_num) (by decide) bridge104 b (by norm_num) (by norm_num)
  have d : 29/250 < firstRoot 2479 :=
    advance (by norm_num) (by decide) bridge112 c (by norm_num) (by norm_num)
  have e : 61/500 < firstRoot 2479 :=
    advance (by norm_num) (by decide) bridge118 d (by norm_num) (by norm_num)
  exact e.trans_le (firstRoot_strictAnti.antitone (by omega : n ≤ 2479))

theorem reach1245 (hn : n+1 ≤ 2480) : 249/2000 < firstRoot n := by
  have h : 249/2000 < firstRoot 2479 :=
    advance (by norm_num) (by decide) bridge122 (reach122 (by decide)) (by norm_num) (by norm_num)
  exact h.trans_le (firstRoot_strictAnti.antitone (by omega : n ≤ 2479))

theorem reach_first {k : ℕ} (lo : 6 ≤ k) (hi : k+1 ≤ 2480) (hn : n ≤ k)
    (small : ((k:ℝ)+1)*((b-63/500)^2 + 1036484227/17592186044416) <
      2683552834863/17592186044416 + 7*(1036484227/17592186044416)) : b < firstRoot n := by
  apply lt_of_lt_of_le _ (firstRoot_strictAnti.antitone hn)
  apply advance (by norm_num) lo reach126 (reach1245 hi) _ small
  have bound : (k:ℝ)+1 ≤ 2480 := by exact_mod_cast hi
  linarith only [bound]

theorem sizes_reach :
    (∀ n : ℕ, n+1 ≤ 2480 → 255321/2000000 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 2479 → 63833/500000 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 2478 → 12767/100000 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 2431 → 16/125 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 2413 → 602/4699 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 2041 → 13/100 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 1571 → 62/469 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 445 → 1/7 < firstRoot n) := by
  exact ⟨fun _ _ => reach_first (k := 2479) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => reach_first (k := 2478) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => reach_first (k := 2477) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => reach_first (k := 2430) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => reach_first (k := 2412) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => reach_first (k := 2040) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => reach_first (k := 1570) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => reach_first (k := 444) (by decide) (by decide) (by omega) (by norm_num)⟩

theorem first2480 (hn : n+1 ≤ 2480) : 6383/50000 < firstRoot n :=
  lt_trans (by norm_num) (sizes_reach.1 _ hn)

theorem free2480 (hn : n+1 ≤ 2480) (hb : 0 < b) (hi : b ≤ 6383/50000) :
    (D b n).det ≠ 0 := by
  intro hr
  exact (first2480 hn).not_ge (((firstRoot_least n).2 ⟨hb, hr⟩).trans hi)

theorem negative2480 (hn : n+1 ≤ 2480) (hb : 0 < b) (hi : b ≤ 6383/50000) :
    ∃ u s, Good (D b n) u s ∧ s < 0 :=
  negative_before_first hb (hi.trans_lt (first2480 hn))

theorem strict_of_reach_tail
    (tail : ∀ n : ℕ, 2480 ≤ n+1 → ∀ v : Cube n → ℝ,
      1/33000 * (v ⬝ᵥ v) ≤ q (D (6383/50000) n) v) :
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Set.Icc 0 (1/2 : ℝ) ∧ KitaevLimit.densityE α = 0} p ∧
      p ≤ 50000/106383 ∧ p < 47/100 := by
  obtain ⟨_,_,_,p,hp,_⟩ := bracket
  have he : (0:ℝ) < 6383/50000 := by norm_num
  have sign (k : ℕ) : ∃ u s, Good (D (6383/50000) k) u s ∧ s < 0 := by
    induction k with
    | zero => exact negative2480 (by decide) he le_rfl
    | succ k ih =>
      by_cases ok : k+2 ≤ 2480
      · exact negative2480 ok he le_rfl
      · exact step_sign_quartic (site he k) he (κ := 1/33000) (by norm_num)
          (by norm_num) (tail k (by omega)) (tail (k+1) (by omega)) ih
  have zero : KitaevLimit.densityE (50000/106383) = 0 := by
    apply density_zero_of_trials (by norm_num) (by norm_num)
    rw [show (1-2*(50000/106383:ℝ))/(50000/106383) = 6383/50000 by norm_num]
    intro k
    obtain ⟨u, s, h, hs⟩ := sign k
    have := ground_ge he h
    refine ⟨u, h.unit, ?_⟩
    rw [q, h.eig, dotProduct_smul, smul_dotProduct, h.unit, smul_eq_mul, smul_eq_mul]
    nlinarith
  have up : p ≤ 50000/106383 := hp.2 ⟨⟨by norm_num, by norm_num⟩,zero⟩
  exact ⟨p, hp, up, up.trans_lt (by norm_num)⟩

end
end Theory.KitaevCut.Count.Lift

#audit_theorem Theory.KitaevCut.Count.Lift.reach126
#audit_theorem Theory.KitaevCut.Count.Lift.reach122
#audit_theorem Theory.KitaevCut.Count.Lift.reach1245
#audit_theorem Theory.KitaevCut.Count.Lift.reach_first
#audit_theorem Theory.KitaevCut.Count.Lift.sizes_reach
#audit_theorem Theory.KitaevCut.Count.Lift.first2480
#audit_theorem Theory.KitaevCut.Count.Lift.free2480
#audit_theorem Theory.KitaevCut.Count.Lift.negative2480
#audit_theorem Theory.KitaevCut.Count.Lift.strict_of_reach_tail
