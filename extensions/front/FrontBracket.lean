import FrontTables
import FrontNodes
import LiftBracket

/-! An all-length bound at epsilon = 21/250, and its consequences for the first zero. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Front
open Matrix Set KitaevLimit

variable {p α : ℝ}

theorem square (n : ℕ) (v : Cube n → ℝ) :
    1/7000 * (v ⬝ᵥ v) ≤ q (D (21/250) n) v :=
  Tables.lower (by norm_num) le_rfl energy noise n v

theorem zero : densityE (250/521) = 0 := by
  apply density_zero_cubic (κ := 1/7000) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1-2*(250/521:ℝ))/(250/521) = 21/250 by norm_num]
  exact square

theorem limit_lower : 21/250 ≤ lastLimit := by
  apply le_lastLimit_of_zero (by norm_num)
  rw [bulk, show (1:ℝ)/(2+21/250) = 250/521 by norm_num]
  exact zero

theorem root_exclusion {n : ℕ} {e : ℝ} (he : 0 < e) (h : (D e n).det = 0) :
    1/7000 ≤ ((n:ℝ)+1)*(e-21/250)^2 :=
  root_distance (by norm_num : (0:ℝ) < 21/250) he (square n) h

theorem small_above (lo : 250/521 ≤ α) (hi : α ≤ 1/2) :
    densityE α ≤ 418609/86322618018 := by
  rcases le_total α (50000/103553) with h | h
  · have b := density_between_zeros (by norm_num) (by norm_num) ⟨lo,h⟩ zero
      (Lift.zero le_rfl (by norm_num))
    have s : √(2 * densityE α) ≤ 647/207753 := by linarith
    have t := pow_le_pow_left₀ (Real.sqrt_nonneg _) s 2
    have ht := density_nonneg (α := α) ⟨by linarith,hi⟩
    rw [Real.sq_sqrt (by positivity)] at t
    linarith
  rw [Lift.zero h hi]
  norm_num

theorem after_zero (hp : 0.4601 < p) (zp : densityE p = 0) (hx : α ∈ Icc p (1/2 : ℝ)) :
    densityE α < 10584088641/47963588177282 := by
  rcases le_total α (250/521) with h | h
  · have b := density_between_zeros (by linarith : 0 ≤ p) (by norm_num) ⟨hx.1,h⟩ zp zero
    have s := Real.sqrt_nonneg (2 * densityE α)
    have t : √(2 * densityE α) < 102879/4897121 := by
      linarith only [b, hp, mul_nonneg (sub_nonneg.mpr hp.le) s]
    have ht := density_nonneg (α := α) ⟨by linarith [hx.1], hx.2⟩
    have sq := pow_lt_pow_left₀ t s (by decide : (2:ℕ) ≠ 0)
    rw [Real.sq_sqrt (by positivity)] at sq
    linarith
  exact (small_above h hx.2).trans_lt (by norm_num)

theorem bracket :
    21/250 ≤ lastLimit ∧ lastLimit < 798/4601 ∧ densityE (250/521) = 0 ∧
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p ∧
      0.4601 + 2/10^28 < p ∧ p = 1/(2+lastLimit) ∧ p ≤ 250/521 ∧
      250/521 < (0.479847:ℝ) ∧
      (∀ α ∈ Icc (50000/103553) (1/2 : ℝ), densityE α = 0) ∧
      (∀ α ∈ Icc p (1/2 : ℝ), densityE α < 10584088641/47963588177282) := by
  obtain ⟨_,_,l,p,hp,lo,eq,_,_,_,whole,_⟩ := Lift.bracket
  exact ⟨limit_lower,l,zero,p,hp,lo,eq,hp.2 ⟨⟨by norm_num, by norm_num⟩,zero⟩,by norm_num,
    whole,fun _ h => after_zero (by linarith) hp.1.2 h⟩

end Theory.KitaevCut.Count.Front

#audit_theorem Theory.KitaevCut.Count.Front.square
#audit_theorem Theory.KitaevCut.Count.Front.zero
#audit_theorem Theory.KitaevCut.Count.Front.limit_lower
#audit_theorem Theory.KitaevCut.Count.Front.root_exclusion
#audit_theorem Theory.KitaevCut.Count.Front.small_above
#audit_theorem Theory.KitaevCut.Count.Front.after_zero
#audit_theorem Theory.KitaevCut.Count.Front.bracket
