import MarkRunBlock

/-!
# Bounding the total path weight from below using a ratio comparison
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.MarkRun
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter PathGap Central
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a r s t p q K x y α β d δ ε ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Real

theorem choose_pos (n : ℕ) (hj : j ≤ steps n) :
    (0:ℝ) < ((trials n).choose j:ℝ) :=
  by exact_mod_cast Nat.choose_pos (trials_ge hj)

theorem start (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hz : densityE α = 0)
    (n : ℕ) :
    ((n+3:ℕ):ℝ)^steps n ≤ (2:ℝ)^(32*(n+3))*ratio n (steps n) (index n α) := by
  have h := pass ha hz n
  have hj := choose_pos n (index_lt n (transform_mem ha)).le
  change (0:ℝ) < ((trials n).choose (index n α):ℝ) at hj
  rw [ratio,← mul_div_assoc,← trials,le_div_iff₀ hj]
  exact_mod_cast (show (n+3)^steps n * (trials n).choose (index n α) ≤
    2^(32*(n+3)) * count n (steps n) (index n α) from h)

theorem transfer (hx : x ∈ Ioc (0:ℝ) (1/12))
    (h : ((n+3:ℕ):ℝ)^steps n ≤ t * ratio n (steps n) (focus n x)) (ht : 0 ≤ t) :
    1 ≤ (4:ℝ)^(n+3) * t * mass ((1-x)/2) n (steps n) := by
  have hc := Ioc_subset_Icc_self hx
  have hi : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,by linarith [hx.2]⟩
  have ha : (1-x)/2 ∈ Ioc (0:ℝ) (1/2) := ⟨by linarith [hi.2],by linarith [hi.1]⟩
  have hj := choose_pos n (index_lt n hc).le
  rw [ratio,← mul_div_assoc,← trials,le_div_iff₀ hj,mul_comm] at h
  have hw : prob (trials n) (focus n x) x ≤ t * scaled n (focus n x) x := by
    rw [prob,scaled,← mul_assoc,← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr h)
      (mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg (sub_nonneg.mpr hi.2.le) _))
  rw [scaled_term] at hw
  have hp := (index_mode n hc).lower (Ioo_subset_Ico_self hi)
  have hq : ((trials n:ℝ)+1) ≤ (4:ℝ)^(n+3) := by exact_mod_cast trial_bound n
  have hh := mul_le_mul hq hw (prob_nonneg (Ioo_subset_Icc_self hi) _ _) (by positivity)
  rw [← mul_assoc] at hh
  exact (hp.trans hh).trans (mul_le_mul_of_nonneg_left
    (term_le_mass ha (index_lt n hc).le) (by positivity))

end
end Theory.KitaevPauli.Ring.MarkRun
