import Large047
import Quartic
import H126WideGood

/-! First determinant roots with 192 compression levels. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Lift
open Finset Matrix Window Cert
noncomputable section

variable {a b h d l r m : ℝ} {n N : ℕ}

theorem from_eight {w : RawH} (hw : w.Good) (h₇ : w.h = 7) (ha : 0 < a)
    (eq₁ : w.ε = a) (eq₂ : (w.d0:ℝ)/2^44 = d) (eq₃ : -(w.c':ℝ)/2^44 = h-2*d)
    (hn : 8 ≤ n) (v : Cube n → ℝ) :
    (h - d*((n:ℝ)-6)) * (v ⬝ᵥ v) ≤ q (D a n) v := by
  refine low_of_chain ha (fun ψ _ => ?_) v
  have low := (RawH.packed hw).unfold.low (by omega) (show w.h+1 ≤ n by omega) (ext ψ)
  rw [h₇] at low
  rw [eq₁, eq₂, ← neg_div, eq₃] at low
  rw [E_ext, sum_ext', mul_sum]
  push_cast at low
  convert low using 2
  ring

theorem nine126 :
    Estimate (63/500) (2669042268556/17592186044416) (956616302/17592186044416) := by
  intro n hn v
  by_cases h : 8 ≤ n
  · exact from_eight H126Wide_good (by decide +kernel) (by norm_num)
      (by rw [RawH.ε, show H126Wide.u = 63 by decide +kernel, show H126Wide.q = 125 by decide +kernel]
          norm_num)
      (by rw [show H126Wide.d0 = 956616302 by decide +kernel]; norm_num)
      (by rw [show H126Wide.c' = -2667129035952 by decide +kernel]; norm_num) h v
  · have old := scale126 n hn v
    have small : n = 6 ∨ n = 7 := by omega
    rcases small with rfl | rfl <;> norm_num at old ⊢ <;>
      linarith only [old, dot_self_nonneg v]

theorem nine1205 (hn : n+1 ≤ 2662) : 241/2000 < firstRoot n := by
  have initial : 39/500 < firstRoot 2661 :=
    Band.limit_lower.trans_lt (rootLimit_lt 2661)
  have a : 17/200 < firstRoot 2661 :=
    advance (by norm_num) (by decide) bridge78 initial (by norm_num) (by norm_num)
  have b : 1/10 < firstRoot 2661 :=
    advance (by norm_num) (by decide) bridge92 a (by norm_num) (by norm_num)
  have c : 109/1000 < firstRoot 2661 :=
    advance (by norm_num) (by decide) bridge104 b (by norm_num) (by norm_num)
  have d : 23/200 < firstRoot 2661 :=
    advance (by norm_num) (by decide) bridge112 c (by norm_num) (by norm_num)
  have e : 241/2000 < firstRoot 2661 :=
    advance (by norm_num) (by decide) bridge118 d (by norm_num) (by norm_num)
  exact e.trans_le (firstRoot_strictAnti.antitone (by omega : n ≤ 2661))

theorem nine12437 (hn : n+1 ≤ 2662) : 12437/100000 < firstRoot n := by
  have h : 12437/100000 < firstRoot 2661 :=
    advance (by norm_num) (by decide) bridge122 (nine1205 (by decide)) (by norm_num) (by norm_num)
  exact h.trans_le (firstRoot_strictAnti.antitone (by omega : n ≤ 2661))

theorem nine_first {k : ℕ} (lo : 6 ≤ k) (hi : k+1 ≤ 2662) (hn : n ≤ k)
    (small : ((k:ℝ)+1)*((b-63/500)^2 + 956616302/17592186044416) <
      2669042268556/17592186044416 + 7*(956616302/17592186044416)) : b < firstRoot n := by
  apply lt_of_lt_of_le _ (firstRoot_strictAnti.antitone hn)
  apply advance (by norm_num) lo nine126 (nine12437 hi) _ small
  have bound : (k:ℝ)+1 ≤ 2662 := by exact_mod_cast hi
  linarith only [bound]

theorem sizes_nine :
    (∀ n : ℕ, n+1 ≤ 2662 → 255321/2000000 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 2661 → 63833/500000 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 2660 → 12767/100000 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 2605 → 16/125 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 2584 → 602/4699 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 2161 → 13/100 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 1639 → 62/469 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 449 → 1/7 < firstRoot n) := by
  exact ⟨fun _ _ => nine_first (k := 2661) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => nine_first (k := 2660) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => nine_first (k := 2659) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => nine_first (k := 2604) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => nine_first (k := 2583) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => nine_first (k := 2160) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => nine_first (k := 1638) (by decide) (by decide) (by omega) (by norm_num),
    fun _ _ => nine_first (k := 448) (by decide) (by decide) (by omega) (by norm_num)⟩

theorem first2662 (hn : n+1 ≤ 2662) : 6383/50000 < firstRoot n :=
  lt_trans (by norm_num) (sizes_nine.1 _ hn)

theorem free2662 (hn : n+1 ≤ 2662) (hb : 0 < b) (hi : b ≤ 6383/50000) :
    (D b n).det ≠ 0 := by
  intro hr
  exact (first2662 hn).not_ge (((firstRoot_least n).2 ⟨hb, hr⟩).trans hi)

theorem negative2662 (hn : n+1 ≤ 2662) (hb : 0 < b) (hi : b ≤ 6383/50000) :
    ∃ u s, Good (D b n) u s ∧ s < 0 :=
  negative_before_first hb (hi.trans_lt (first2662 hn))

theorem strict_of_nine_tail
    (tail : ∀ n : ℕ, 2662 ≤ n+1 → ∀ v : Cube n → ℝ,
      1/33000 * (v ⬝ᵥ v) ≤ q (D (6383/50000) n) v) :
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Set.Icc 0 (1/2 : ℝ) ∧ KitaevLimit.densityE α = 0} p ∧
      p ≤ 50000/106383 ∧ p < 47/100 := by
  obtain ⟨_,_,_,p,hp,_⟩ := bracket
  have he : (0:ℝ) < 6383/50000 := by norm_num
  have sign (k : ℕ) : ∃ u s, Good (D (6383/50000) k) u s ∧ s < 0 := by
    induction k with
    | zero => exact negative2662 (by decide) he le_rfl
    | succ k ih =>
      by_cases ok : k+2 ≤ 2662
      · exact negative2662 ok he le_rfl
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

#audit_theorem Theory.KitaevCut.Count.Lift.from_eight
#audit_theorem Theory.KitaevCut.Count.Lift.nine126
#audit_theorem Theory.KitaevCut.Count.Lift.nine1205
#audit_theorem Theory.KitaevCut.Count.Lift.nine12437
#audit_theorem Theory.KitaevCut.Count.Lift.nine_first
#audit_theorem Theory.KitaevCut.Count.Lift.sizes_nine
#audit_theorem Theory.KitaevCut.Count.Lift.first2662
#audit_theorem Theory.KitaevCut.Count.Lift.free2662
#audit_theorem Theory.KitaevCut.Count.Lift.negative2662
#audit_theorem Theory.KitaevCut.Count.Lift.strict_of_nine_tail
