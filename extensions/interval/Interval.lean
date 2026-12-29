import ProofAudit
import Zero
import WideNodes
import WideTables
import RootDistance
import Kitaev.Modulus

/-!
# A larger interval of zero energy density

The additional interval has its own square bound, including the two endpoints.
Theorem A applies directly. The square bound also excludes a size-dependent
interval just to the right of the new endpoint in the determinant variable.
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Wide
open Matrix Set KitaevLimit

variable {e α p : ℝ}

/-- Every length, including chains shorter than the first block. -/
theorem square (lo : 31/500 ≤ e) (hi : e ≤ 8/125) (n : ℕ) (v : Cube n → ℝ) :
    1827/409600 * (v ⬝ᵥ v) ≤ q (D e n) v :=
  Tables.lower (by linarith) hi (energy lo hi) (noise (by linarith) lo hi) n v

/-- Zero density on the entire closed interval, without assuming a single transition. -/
theorem zero (lo : 125/258 ≤ α) (hi : α ≤ 1/2) : densityE α = 0 := by
  rcases le_total (500/1031) α with h | h
  · exact density_zero_range h hi
  have pos : 0 < α := by linarith
  have el : 31/500 ≤ (1-2*α)/α := (le_div_iff₀ pos).mpr (by linarith)
  have eu : (1-2*α)/α ≤ 8/125 := (div_le_iff₀ pos).mpr (by linarith)
  apply density_zero (by linarith) (by linarith) (κ := 1827/409600) _ (square el eu)
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ (1-2*α)/α) eu 2
  linarith

theorem limit_lower : 8/125 ≤ rootLimit := by
  apply le_rootLimit_of_square
  intro z hz n
  rcases le_total z (31/500) with h | h
  · exact ⟨1/1000, by norm_num, square_lower hz.1 h n⟩
  · exact ⟨1827/409600, by norm_num, square h hz.2 n⟩

/-- For a charge on n bits, every positive root lies at least
√(1827/(409600(n+1))) to the right of 8/125. -/
theorem root_window {n : ℕ} (he : 0 < e) (hr : (D e n).det = 0) :
    8/125 + Real.sqrt (1827/409600/((n:ℝ)+1)) ≤ e := by
  have h := root_distance (by norm_num : (0:ℝ) < 8/125) he
    (square (by norm_num) le_rfl n) hr
  have lo := (limit_lower.trans_lt (rootLimit_lt n)).trans_le ((firstRoot_least n).2 ⟨he,hr⟩)
  have s : 1827/409600/((n:ℝ)+1) ≤ (e-8/125)^2 :=
    (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact h)
  linarith only [Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr lo.le, s⟩]

/-- Exact upper bound on a possible return to positive energy after a zero. -/
theorem after_zero (hp : 0.4601 < p) (zp : densityE p = 0)
    (hx : α ∈ Icc p (1/2 : ℝ)) :
    densityE α < 990423841/2969625847682 := by
  rcases le_total α (125/258) with h | h
  · have bound := density_between_zeros (by linarith : 0 ≤ p) (by norm_num) ⟨hx.1,h⟩ zp
      (zero le_rfl (by norm_num))
    have hs := Real.sqrt_nonneg (2 * densityE α)
    have ht : √(2 * densityE α) < 31471/1218529 := by
      linarith only [bound, hp, mul_nonneg (sub_nonneg.mpr hp.le) hs]
    have he := density_nonneg (α := α) ⟨by linarith [hx.1], hx.2⟩
    have sq := pow_lt_pow_left₀ ht hs (by decide : (2:ℕ) ≠ 0)
    rw [Real.sq_sqrt (by positivity)] at sq
    linarith only [sq]
  rw [zero h hx.2]
  norm_num

end Theory.KitaevCut.Wide

#audit_theorem Theory.KitaevCut.charge_difference
#audit_theorem Theory.KitaevCut.root_distance
#audit_theorem Theory.KitaevCut.Wide.square
#audit_theorem Theory.KitaevCut.Wide.zero
#audit_theorem Theory.KitaevCut.Wide.limit_lower
#audit_theorem Theory.KitaevCut.Wide.root_window
#audit_theorem Theory.KitaevCut.Wide.after_zero
