import ReachBracket
import DepthANodes
import DepthATables
import DepthNodes
import DepthTables

/-! Extend the interval of zero density with the all-length estimate. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Depth
open Matrix Set KitaevLimit

variable {e α p : ℝ}

theorem square (lo : 17/250 ≤ e) (hi : e ≤ 353/5000) (n : ℕ) (v : Cube n → ℝ) :
    1/16384 * (v ⬝ᵥ v) ≤ q (D e n) v := by
  rcases le_total e (7/100) with h | lo
  · exact DepthA.Tables.lower (by linarith) h (DepthA.energy lo h) (DepthA.noise (by linarith) lo h) n v
  exact Tables.lower (by linarith) hi (energy lo hi) (noise (by linarith) lo hi) n v

theorem zero (lo : 5000/10353 ≤ α) (hi : α ≤ 1/2) : densityE α = 0 := by
  rcases le_total (250/517) α with h | h
  · exact Reach.zero h hi
  have pos : 0 < α := by linarith
  have el : 17/250 ≤ (1-2*α)/α := (le_div_iff₀ pos).mpr (by linarith)
  have eu : (1-2*α)/α ≤ 353/5000 := (div_le_iff₀ pos).mpr (by linarith)
  apply density_zero_cubic (by linarith) (by linarith) (κ := 1/16384) _ (square el eu)
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ (1-2*α)/α) eu 3
  linarith

theorem limit_lower : 353/5000 ≤ rootLimit := by
  apply le_rootLimit_iff.mpr
  intro n
  refine ⟨n, le_rfl, ?_⟩
  intro z hz root
  have le := (firstRoot_least n).2 ⟨hz.1,root⟩
  have lo : 17/250 ≤ z := (Reach.limit_lower.trans (rootLimit_lt n).le).trans le
  have h := root_distance hz.1 hz.1 (square lo hz.2 n) root
  norm_num at h

noncomputable def cutoff (n : ℕ) : ℝ :=
  max (Reach.cutoff n) (353/5000 + Real.sqrt (1/16384/((n:ℝ)+1)))

theorem root_window {n : ℕ} (he : 0 < e) (hr : (D e n).det = 0) :
    cutoff n ≤ e := by
  refine max_le (Reach.root_window he hr) ?_
  have h := root_distance (by norm_num : (0:ℝ) < 353/5000) he
    (square (by norm_num) le_rfl n) hr
  have lo := (limit_lower.trans_lt (rootLimit_lt n)).trans_le ((firstRoot_least n).2 ⟨he,hr⟩)
  have s : 1/16384/((n:ℝ)+1) ≤ (e-353/5000)^2 :=
    (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact h)
  linarith only [Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr lo.le, s⟩]

/-- Beyond 357 free bits the new exclusion dominates both earlier ones. -/
theorem cutoff_exact (n : ℕ) :
    cutoff n = if n ≤ 357 then 33/500 + Real.sqrt (9/1000/((n:ℝ)+1))
               else 353/5000 + Real.sqrt (1/16384/((n:ℝ)+1)) := by
  have pos : 0 < Real.sqrt ((n:ℝ)+1) := by positivity
  have r : Real.sqrt (1/16384) = 1/128 := by
    rw [show (1/16384:ℝ) = (1/128)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [cutoff, Reach.cutoff]
  split
  · rename_i h
    have old := Reach.cutoff_switch n
    simp only [ite_eq_left (show n ≤ 1568 by omega)] at old
    rw [max_eq_left old.le]
    apply max_eq_left
    have small : (n:ℝ) ≤ 357 := by exact_mod_cast h
    have t : Real.sqrt ((n:ℝ)+1) ≤ 18.921 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have s : (0.094868:ℝ) ≤ Real.sqrt (9/1000) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1/16384), Real.sqrt_div (by norm_num : (0:ℝ) ≤ 9/1000), r]
    field_simp
    linarith
  · rename_i h
    have big : (358:ℝ) ≤ n := by exact_mod_cast (by omega : 358 ≤ n)
    have t : 18.947 ≤ Real.sqrt ((n:ℝ)+1) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    have s : Real.sqrt (9/1000) ≤ (0.094869:ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have c : Real.sqrt (1/4096) = 1/64 := by
      rw [show (1/4096:ℝ) = (1/64)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    apply max_eq_right
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1/16384), Real.sqrt_div (by norm_num : (0:ℝ) ≤ 9/1000),
        Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1/4096), r, c]
    apply max_le <;> field_simp <;> linarith

theorem after_zero (hp : 0.4601 < p) (zp : densityE p = 0)
    (hx : α ∈ Icc p (1/2 : ℝ)) :
    densityE α < 5597232027409/19064855664054818 := by
  rcases le_total α (5000/10353) with h | h
  · have bound := density_between_zeros (by linarith : 0 ≤ p) (by norm_num) ⟨hx.1,h⟩ zp
      (zero le_rfl (by norm_num))
    have hs := Real.sqrt_nonneg (2 * densityE α)
    have ht : √(2 * densityE α) < 2365847/97634153 := by
      linarith only [bound, hp, mul_nonneg (sub_nonneg.mpr hp.le) hs]
    have he := density_nonneg (α := α) ⟨by linarith [hx.1], hx.2⟩
    have sq := pow_lt_pow_left₀ ht hs (by decide : (2:ℕ) ≠ 0)
    rw [Real.sq_sqrt (by positivity)] at sq
    linarith only [sq]
  rw [zero h hx.2]
  norm_num

end Theory.KitaevCut.Count.Depth

#audit_theorem Theory.KitaevCut.Count.Depth.square
#audit_theorem Theory.KitaevCut.Count.Depth.zero
#audit_theorem Theory.KitaevCut.Count.Depth.limit_lower
#audit_theorem Theory.KitaevCut.Count.Depth.root_window
#audit_theorem Theory.KitaevCut.Count.Depth.cutoff_exact
#audit_theorem Theory.KitaevCut.Count.Depth.after_zero
