import CreditTables
import CreditNodes
import LiftBracket

/-! An all-length bound at epsilon = 39/500, and its consequences for the first zero. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Credit
open Matrix Set KitaevLimit

variable {p α : ℝ}

theorem square (n : ℕ) (v : Cube n → ℝ) :
    1/200 * (v ⬝ᵥ v) ≤ q (D (39/500) n) v :=
  Tables.lower (by norm_num) le_rfl energy noise n v

theorem zero : densityE (500/1039) = 0 := by
  apply density_zero_cubic (κ := 1/200) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1-2*(500/1039:ℝ))/(500/1039) = 39/500 by norm_num]
  exact square

theorem limit_lower : 39/500 ≤ lastLimit := by
  apply le_lastLimit_of_zero (by norm_num)
  rw [bulk, show (1:ℝ)/(2+39/500) = 500/1039 by norm_num]
  exact zero

theorem root_exclusion {n : ℕ} {e : ℝ} (he : 0 < e) (h : (D e n).det = 0) :
    1/200 ≤ ((n:ℝ)+1)*(e-39/500)^2 :=
  root_distance (by norm_num : (0:ℝ) < 39/500) he (square n) h

theorem small_above (lo : 500/1039 ≤ α) (hi : α ≤ 1/2) :
    densityE α ≤ 120409/86073494418 := by
  rcases le_total α (50000/103553) with h | h
  · have b := density_between_zeros (by norm_num) (by norm_num) ⟨lo,h⟩ zero
      (Lift.zero le_rfl (by norm_num))
    have s : √(2 * densityE α) ≤ 347/207453 := by linarith
    have t := pow_le_pow_left₀ (Real.sqrt_nonneg _) s 2
    have ht := density_nonneg (α := α) ⟨by linarith,hi⟩
    rw [Real.sq_sqrt (by positivity)] at t
    linarith
  rw [Lift.zero h hi]
  norm_num

theorem after_zero (hp : 0.4601 < p) (zp : densityE p = 0) (hx : α ∈ Icc p (1/2 : ℝ)) :
    densityE α < 48207032721/191313974065442 := by
  rcases le_total α (500/1039) with h | h
  · have b := density_between_zeros (by linarith : 0 ≤ p) (by norm_num) ⟨hx.1,h⟩ zp zero
    have s := Real.sqrt_nonneg (2 * densityE α)
    have t : √(2 * densityE α) < 219561/9780439 := by
      linarith only [b, hp, mul_nonneg (sub_nonneg.mpr hp.le) s]
    have ht := density_nonneg (α := α) ⟨by linarith [hx.1], hx.2⟩
    have sq := pow_lt_pow_left₀ t s (by decide : (2:ℕ) ≠ 0)
    rw [Real.sq_sqrt (by positivity)] at sq
    linarith
  exact (small_above h hx.2).trans_lt (by norm_num)

theorem bracket :
    39/500 ≤ lastLimit ∧ lastLimit < 798/4601 ∧ densityE (500/1039) = 0 ∧
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p ∧
      0.4601 + 2/10^28 < p ∧ p = 1/(2+lastLimit) ∧ p ≤ 500/1039 ∧
      500/1039 < (0.481232:ℝ) ∧
      (∀ α ∈ Icc (50000/103553) (1/2 : ℝ), densityE α = 0) ∧
      (∀ α ∈ Icc p (1/2 : ℝ), densityE α < 48207032721/191313974065442) := by
  obtain ⟨_,_,l,p,hp,lo,eq,_,_,_,whole,_⟩ := Lift.bracket
  exact ⟨limit_lower,l,zero,p,hp,lo,eq,hp.2 ⟨⟨by norm_num, by norm_num⟩,zero⟩,by norm_num,
    whole,fun _ h => after_zero (by linarith) hp.1.2 h⟩

end Theory.KitaevCut.Count.Credit

#audit_theorem Theory.KitaevCut.Count.Credit.square
#audit_theorem Theory.KitaevCut.Count.Credit.zero
#audit_theorem Theory.KitaevCut.Count.Credit.limit_lower
#audit_theorem Theory.KitaevCut.Count.Credit.root_exclusion
#audit_theorem Theory.KitaevCut.Count.Credit.small_above
#audit_theorem Theory.KitaevCut.Count.Credit.after_zero
#audit_theorem Theory.KitaevCut.Count.Credit.bracket
