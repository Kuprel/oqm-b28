import DuoLog

/-!
# Every return requires extensive positive covariance
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Duo
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Real

theorem strict_parameter (ha : α ∈ Ioo (0:ℝ) (1/2)) (hab : α < β) :
    parameter β < parameter α := by
  have hp := ha.1
  have hq := hp.trans hab
  rw [parameter,parameter,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem finite_covariance (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (hab : α < β) (hz : densityE α = 0) (n : ℕ) :
    ∃ x ∈ Ioo (parameter β) (parameter α), ∃ y ∈ Ioo (0:ℝ) (parameter α),
      2*((n+3:ℕ):ℝ)*(((n+3:ℕ):ℝ)*densityE β - 1) * x*y <
        (parameter α^2-parameter β^2)*covariance n ((n+3)^2) x y := by
  obtain ⟨u,hu,v,hv,h⟩ := diagonal (parameter_pos hb) (strict_parameter ha hab) n ((n+3)^2)
  rw [score_mass ha,score_mass hb] at h
  have hp := (parameter_pos hb).trans hu.1
  refine ⟨u,hu,v,hv,?_⟩
  rw [mixed_eq hp.le hv.1.le]
  have he := (abs_le.mp (Theory.KitaevBlock.Tilt.quarter n (Ioo_subset_Icc_self hb))).1
  have hn : 0 < ((n+3:ℕ):ℝ) := by positivity
  have ht : 2*((n+3:ℕ):ℝ)*(((n+3:ℕ):ℝ)*densityE β - 1) <
      (parameter α^2-parameter β^2)*mixed n ((n+3)^2) u v := by
    linarith only [log_loss hb n,log_zero ha hz n,h,mul_le_mul_of_nonneg_left he hn.le,
      mul_lt_mul_of_pos_left log_two_lt_d9 hn,hn]
  linarith only [mul_lt_mul_of_pos_right ht (mul_pos hp hv.1)]

theorem positive_covariance (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (hab : α < β) (hz : densityE α = 0) (hf : 0 < densityE β) :
    ∃ m : ℕ, ∀ n ≥ m,
      ∃ x ∈ Ioo (parameter β) (parameter α), ∃ y ∈ Ioo (0:ℝ) (parameter α),
        densityE β * (((n+3)^2:ℕ):ℝ) * x*y <
          (parameter α^2-parameter β^2)*covariance n ((n+3)^2) x y := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2/densityE β)
  refine ⟨m,fun n hn => ?_⟩
  have hp : (m:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast hn.trans (by omega : n ≤ n+3)
  have h := (div_lt_iff₀ hf).mp (hm.trans_le hp)
  obtain ⟨u,hu,v,hv,he⟩ := finite_covariance ha hb hab hz n
  have hpu := (parameter_pos hb).trans hu.1
  refine ⟨u,hu,v,hv,lt_trans ?_ he⟩
  rw [Nat.cast_pow]
  apply mul_lt_mul_of_pos_right _ hv.1
  apply mul_lt_mul_of_pos_right _ hpu
  linarith only [mul_lt_mul_of_pos_left h (show 0 < ((n+3:ℕ):ℝ) by positivity)]

end
end Theory.KitaevPauli.Ring.Duo
