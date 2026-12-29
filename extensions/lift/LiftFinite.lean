import LiftNodes
import DepthBracket

/-! Keep the signed square bound as a function of length. This gives a stronger
finite exclusion near the requested coupling, including the last admissible length. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Lift
open Finset Window Cert Matrix

variable {e : ℝ} {n : ℕ}

theorem hard_square (hn : 6 ≤ n) (v : Cube n → ℝ) :
    (247781/524288 - 1643843699/17592186044416*((n:ℝ)-6)) * (v ⬝ᵥ v) ≤ q (D (9/125) n) v := by
  obtain ⟨R,⟨H⟩⟩ := NodeW.of W072_good (by decide +kernel)
  refine low_of_chain (by norm_num) (fun ψ _ => ?_) v
  have h := H.low (by norm_num) hn (ext ψ)
  rw [show W072.liftNum.e = 9/125 by decide +kernel,
      show W072.liftNum.d = 1643843699/17592186044416 by decide +kernel,
      show W072.liftNum.q = -247781/524288 by decide +kernel] at h
  rw [E_ext, sum_ext', mul_sum]
  push_cast at h
  convert h using 2
  ring

/-- Any root forces a quantitative joint restriction on its size and parameter. -/
theorem finite_necessary (hn : 6 ≤ n) (he : 0 < e) (root : (D e n).det = 0) :
    247781/524288 + 7*(1643843699/17592186044416) ≤
      ((n:ℝ)+1)*((e-9/125)^2 + 1643843699/17592186044416) := by
  linarith only [root_distance (by norm_num : (0:ℝ) < 9/125) he (hard_square hn) root]

theorem finite_first {k : ℕ} (hk : 6 ≤ k) (hn : n ≤ k) (h : 367/5000 ≤ e)
    (small : ((k:ℝ)+1)*((e-9/125)^2 + 1643843699/17592186044416) <
      247781/524288 + 7*(1643843699/17592186044416)) : e < firstRoot n := by
  refine lt_of_lt_of_le ?_ (firstRoot_strictAnti.antitone hn)
  by_contra! le
  obtain ⟨pos,root⟩ := (firstRoot_least k).1
  have lower := Depth.limit_lower.trans_lt (rootLimit_lt k)
  have far := finite_necessary hk pos root
  have dist : (firstRoot k-9/125)^2 ≤ (e-9/125)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (show 0 ≤ e-9/125 by linarith)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact small.not_ge (far.trans (mul_le_mul_of_nonneg_left (add_le_add_left dist _) (by positivity)))

theorem target_sizes :
    (∀ n : ℕ, n+1 ≤ 148 → 6/47 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 146 → 16/125 < firstRoot n) ∧
    (∀ n : ℕ, n+1 ≤ 2132 → 1/12 < firstRoot n) := by
  refine ⟨fun n hn => finite_first (k := 147) (by decide) (by omega) (by norm_num) (by norm_num),
    fun n hn => finite_first (k := 145) (by decide) (by omega) (by norm_num) (by norm_num),
    fun n hn => finite_first (k := 2131) (by decide) (by omega) (by norm_num) (by norm_num)⟩

end Theory.KitaevCut.Count.Lift

#audit_theorem Theory.KitaevCut.Count.Lift.finite_necessary
#audit_theorem Theory.KitaevCut.Count.Lift.target_sizes
