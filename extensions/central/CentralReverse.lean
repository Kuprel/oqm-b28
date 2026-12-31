import CentralBinomial

/-!
# A lower bound on a prescribed binomial probability
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Central
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem power_shift (j : ℕ) (hx : 0 < x) (hp : 0 ≤ p) :
    p^j ≤ x^j * exp ((j:ℝ)*(p/x-1)) := by
  have hh : p ≤ x * exp (p/x-1) := by
    have he := add_one_le_exp (p/x-1)
    rw [sub_add_cancel] at he
    exact (div_le_iff₀ hx).mp he |>.trans_eq (mul_comm _ _)
  rw [exp_natCast_mul,← mul_pow]
  exact pow_le_pow_left₀ hp hh _

theorem prob_shift (hx : x ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ico (0:ℝ) 1)
    (hk : 0 < k) (hj : j ≤ k) (he : (k:ℝ)*p = j) :
    prob k j p ≤ prob k j x * exp (((j:ℝ)-k*x)^2/((k:ℝ)*x*(1-x))) := by
  have hk' : 0 < (k:ℝ) := by positivity
  have h1 := power_shift j hx.1 hp.1
  have h2 := power_shift (k-j) (sub_pos.mpr hx.2) (sub_nonneg.mpr hp.2.le)
  have h3 := mul_le_mul h1 h2 (pow_nonneg (sub_nonneg.mpr hp.2.le) _)
    (mul_nonneg (pow_nonneg hx.1.le _) (exp_nonneg _))
  rw [mul_mul_mul_comm,← exp_add] at h3
  have ht : (j:ℝ)*(p/x-1)+((k-j:ℕ):ℝ)*((1-p)/(1-x)-1) =
      ((j:ℝ)-k*x)^2/((k:ℝ)*x*(1-x)) := by
    have hx0 := hx.1
    have hx1 := sub_pos.mpr hx.2
    rw [Nat.cast_sub hj,← he]
    field_simp
    ring
  rw [ht] at h3
  rw [prob,prob,mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

theorem prob_floor (hx : x ∈ Ioo (0:ℝ) 1) (hj : j < k)
    (hu : ((j:ℝ)-k*x)^2 ≤ a*((k:ℝ)*x*(1-x))) :
    1 ≤ ((k:ℝ)+1) * (prob k j x * exp a) := by
  let p := (j:ℝ)/k
  have hk := Nat.zero_lt_of_lt hj
  have hp : p ∈ Ico (0:ℝ) 1 := ⟨by unfold p; positivity,
    (div_lt_one (by positivity : 0 < (k:ℝ))).mpr (by exact_mod_cast hj)⟩
  have he : (k:ℝ)*p = j := mul_div_cancel₀ _ (by positivity)
  have hm : Mode k j p := ⟨hj.le,by linarith [hp.1],by linarith [hp.2]⟩
  have hd : 0 < (k:ℝ)*x*(1-x) := mul_pos (mul_pos (by positivity) hx.1) (sub_pos.mpr hx.2)
  have hb := exp_le_exp.mpr ((div_le_iff₀ hd).mpr hu)
  exact (hm.lower hp).trans (mul_le_mul_of_nonneg_left
    ((prob_shift hx hp hk hj.le he).trans (mul_le_mul_of_nonneg_left hb
      (prob_nonneg ⟨hx.1.le,hx.2.le⟩ k j))) (by positivity))

end
end Theory.KitaevPauli.Ring.Central
