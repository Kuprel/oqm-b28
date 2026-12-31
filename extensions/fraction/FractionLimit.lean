import FractionWindow

/-!
# Uniform density estimate from a single endpoint fraction
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevPauli.Ring.Fraction
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Terminal
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def fraction (α : ℝ) (n l : ℕ) :=
  (2:ℝ)^(n+2) / sites n * (back (parameter α) n l / paths (parameter α) n l)

def weight (α : ℝ) := (1-2*α)^2

theorem weight_pos (ha : α ∈ Ioo (0:ℝ) (1/2)) : 0 < weight α :=
  pow_pos (by linarith [ha.2]) _

theorem fraction_nonneg (ha : α ∈ Ioo (0:ℝ) (1/2)) (n l : ℕ) : 0 ≤ fraction α n l :=
  mul_nonneg (div_nonneg (by positivity) (sites_pos n).le)
    (div_nonneg (back_nonneg (parameter_pos ha).le n l) (paths_pos (parameter_pos ha).le n l).le)

theorem fraction_eq (ha : α ∈ Ioo (0:ℝ) (1/2)) (n l : ℕ) :
    weight α * fraction α n l = 1-gain α n l := by
  have h : score α n l = sites n * (weight α * fraction α n l) := by
    rw [score,weight,fraction]
    have hn := sites_pos n
    field_simp
  exact mul_left_cancel₀ (sites_pos n).ne' (h.symm.trans (score_eq ha n l))

theorem root_error (ha : α ∈ Ioo (0:ℝ) (1/2)) (h : m ≤ n+3) :
    |m * ((1-root α n)-2*densityE α)| ≤ 2 := by
  have hr := ring_error (Ioo_subset_Icc_self ha) n
  have hs : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  have hr' : |ringE α n - sites n*densityE α| ≤ 1 :=
    hr.trans ((mul_le_mul hs ha.2.le ha.1.le (by norm_num)).trans (by norm_num))
  have he : |sites n * ((1-root α n)-2*densityE α)| ≤ 2 := by
    rw [mul_sub,root_eq,show sites n*(2*densityE α) = 2*(sites n*densityE α) by ring,
      ← mul_sub,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith only [hr']
  rw [abs_mul,abs_of_pos (sites_pos n)] at he
  rw [abs_mul,Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (abs_nonneg _)).trans he

/-- No count comparison is required. The error is uniform over the interior couplings. -/
theorem accuracy (ha : α ∈ Ioo (0:ℝ) (1/2)) (hm : 0 < m)
    (h : m ≤ n+3) (hk : (n+3)*m < l) :
    |m*(weight α * fraction α n l - 2*densityE α)| ≤ 9 := by
  rw [fraction_eq ha]
  obtain ⟨a,b⟩ := both ha hm hk
  obtain ⟨c,d⟩ := abs_le.mp (root_error ha h)
  rw [abs_le]
  constructor <;> linarith only [a,b,c,d]

end
end Theory.KitaevPauli.Ring.Fraction
