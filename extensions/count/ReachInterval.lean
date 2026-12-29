import CountInterval
import ReachNodes
import ReachTables
import Kitaev.Cut.Cubic

/-!
# The second interval and the combined bound

The square estimate here is smaller than the quadratic threshold.
The cubic trial vector suffices. For finite chains we keep the stronger
of the root exclusions from the two right endpoints.
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Reach
open Matrix Set KitaevLimit

variable {e α p : ℝ}

/-- Every length, including chains shorter than the first block. -/
theorem square (lo : 33/500 ≤ e) (hi : e ≤ 17/250) (n : ℕ) (v : Cube n → ℝ) :
    1/4096 * (v ⬝ᵥ v) ≤ q (D e n) v :=
  Tables.lower (by linarith) hi (energy lo hi) (noise (by linarith) lo hi) n v

/-- Zero density on the entire closed interval, without assuming a single transition. -/
theorem zero (lo : 250/517 ≤ α) (hi : α ≤ 1/2) : densityE α = 0 := by
  rcases le_total (500/1033) α with h | h
  · exact Count.zero h hi
  have pos : 0 < α := by linarith
  have el : 33/500 ≤ (1-2*α)/α := (le_div_iff₀ pos).mpr (by linarith)
  have eu : (1-2*α)/α ≤ 17/250 := (div_le_iff₀ pos).mpr (by linarith)
  apply density_zero_cubic (by linarith) (by linarith) (κ := 1/4096) _ (square el eu)
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ (1-2*α)/α) eu 3
  linarith

theorem limit_lower : 17/250 ≤ rootLimit := by
  apply le_rootLimit_of_square
  intro z hz n
  rcases le_total z (33/500) with h | h
  · rcases le_total z (31/500) with small | mid
    · exact ⟨1/1000, by norm_num, square_lower hz.1 small n⟩
    · exact ⟨9/1000, by norm_num, Count.square mid h n⟩
  · exact ⟨1/4096, by norm_num, square h hz.2 n⟩

noncomputable def cutoff (n : ℕ) : ℝ :=
  max (33/500 + Real.sqrt (9/1000/((n:ℝ)+1))) (17/250 + Real.sqrt (1/4096/((n:ℝ)+1)))

/-- Every positive root obeys both exclusions, at every size. -/
theorem root_window {n : ℕ} (he : 0 < e) (hr : (D e n).det = 0) :
    cutoff n ≤ e := by
  refine max_le (Count.root_window he hr) ?_
  have h := root_distance (by norm_num : (0:ℝ) < 17/250) he
    (square (by norm_num) le_rfl n) hr
  have lo := (limit_lower.trans_lt (rootLimit_lt n)).trans_le ((firstRoot_least n).2 ⟨he,hr⟩)
  have s : 1/4096/((n:ℝ)+1) ≤ (e-17/250)^2 :=
    (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact h)
  linarith only [Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr lo.le, s⟩]

/-- The earlier interval excludes more finite roots through 1568 free bits. -/
theorem cutoff_switch (n : ℕ) :
    let first := 33/500 + Real.sqrt (9/1000/((n:ℝ)+1))
    let second := 17/250 + Real.sqrt (1/4096/((n:ℝ)+1))
    if n ≤ 1568 then second < first else first < second := by
  dsimp only
  have z : 0 < Real.sqrt ((n:ℝ)+1) := by positivity
  have c : Real.sqrt (1/4096) = 1/64 := by
    rw [show (1/4096:ℝ) = (1/64)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  split
  · rename_i h
    have small : (n:ℝ) ≤ 1568 := by exact_mod_cast h
    have t : Real.sqrt ((n:ℝ)+1) ≤ 39.611 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have r : (0.094868:ℝ) ≤ Real.sqrt (9/1000) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1/4096), Real.sqrt_div (by norm_num : (0:ℝ) ≤ 9/1000), c]
    field_simp
    linarith
  · rename_i h
    have big : (1569:ℝ) ≤ n := by exact_mod_cast (by omega : 1569 ≤ n)
    have t : 39.623 ≤ Real.sqrt ((n:ℝ)+1) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    have r : Real.sqrt (9/1000) ≤ (0.094869:ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1/4096), Real.sqrt_div (by norm_num : (0:ℝ) ≤ 9/1000), c]
    field_simp
    linarith

/-- Exact upper bound on a possible return to positive energy after a zero. -/
theorem after_zero (hp : 0.4601 < p) (zp : densityE p = 0)
    (hx : α ∈ Icc p (1/2 : ℝ)) :
    densityE α < 14709566089/47603759132178 := by
  rcases le_total α (250/517) with h | h
  · have bound := density_between_zeros (by linarith : 0 ≤ p) (by norm_num) ⟨hx.1,h⟩ zp
      (zero le_rfl (by norm_num))
    have hs := Real.sqrt_nonneg (2 * densityE α)
    have ht : √(2 * densityE α) < 121283/4878717 := by
      linarith only [bound, hp, mul_nonneg (sub_nonneg.mpr hp.le) hs]
    have he := density_nonneg (α := α) ⟨by linarith [hx.1], hx.2⟩
    have sq := pow_lt_pow_left₀ ht hs (by decide : (2:ℕ) ≠ 0)
    rw [Real.sq_sqrt (by positivity)] at sq
    linarith only [sq]
  rw [zero h hx.2]
  norm_num

end Theory.KitaevCut.Count.Reach

#audit_theorem Theory.KitaevCut.Count.Reach.square
#audit_theorem Theory.KitaevCut.Count.Reach.zero
#audit_theorem Theory.KitaevCut.Count.Reach.limit_lower
#audit_theorem Theory.KitaevCut.Count.Reach.root_window
#audit_theorem Theory.KitaevCut.Count.Reach.cutoff_switch
#audit_theorem Theory.KitaevCut.Count.Reach.after_zero
