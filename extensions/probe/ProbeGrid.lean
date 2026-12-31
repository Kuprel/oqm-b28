import ProbePass

/-!
# A grid with only order square-root many tests
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

/-- Lean's size index for a ring of 36 m² sites. -/
def sizeIndex (m : ℕ) := 36*m^2 - 3

def sample (m j : ℕ) : ℝ := 1/2 - (j:ℝ)/(24*m)
def mark (m j : ℕ) : ℕ := 216*m^3*j
def PassAt (m j : ℕ) : Prop := High (sizeIndex m) (mark m j)

theorem size_eq (hm : 0 < m) : sizeIndex m + 3 = 36*m^2 := by
  apply Nat.sub_add_cancel
  have ht : 0 < m^2 := by positivity
  omega

theorem size_ge (hm : 0 < m) : m ≤ sizeIndex m + 3 := by
  rw [size_eq hm]
  have h : m ≤ m*m := by simpa using Nat.mul_le_mul_left m hm
  nlinarith

theorem root_size (hm : 0 < m) : Real.sqrt ((sizeIndex m+3:ℕ):ℝ) = 6*m := by
  rw [size_eq hm]
  push_cast
  rw [show 36*(m:ℝ)^2 = (6*(m:ℝ))^2 by ring,Real.sqrt_sq (by positivity)]

theorem sample_mem (hm : 0 < m) (hj : j ≤ m) :
    sample m j ∈ Icc (11/24:ℝ) (1/2) := by
  have hj' : (j:ℝ) ≤ m := by exact_mod_cast hj
  rw [sample]
  refine ⟨?_,sub_le_self _ (by positivity)⟩
  rw [le_sub_comm,div_le_iff₀ (by positivity : (0:ℝ) < 24*m)]
  linarith only [hj']

theorem sample_anti (hm : 0 < m) : StrictAnti (sample m) := by
  intro i j h
  have h' : (i:ℝ) < j := by exact_mod_cast h
  exact sub_lt_sub_left (div_lt_div_of_pos_right h' (by positivity : (0:ℝ) < 24*m)) _

theorem mark_eq (hm : 0 < m) (hj : j ≤ m) :
    Central.index (sizeIndex m) (sample m j) = mark m j := by
  have h : ((trials (sizeIndex m):ℝ)+1)*(1-2*sample m j) =
      (mark m j:ℝ) + (j:ℝ)/(12*m) := by
    rw [trials,steps,size_eq hm,sample,mark]
    push_cast
    field_simp
    ring
  rw [Central.index,focus,h]
  apply Nat.floor_eq_iff (by positivity) |>.mpr
  refine ⟨le_add_of_nonneg_right (by positivity),add_lt_add_right ?_ _⟩
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < 12*m)]
  have hj' : (j:ℝ) ≤ m := by exact_mod_cast hj
  linarith only [hj',show (0:ℝ) < m by exact_mod_cast hm]

theorem passAt_iff (hm : 0 < m) (hj : j ≤ m) :
    PassAt m j ↔ Test (sizeIndex m) (sample m j) := by
  rw [PassAt,Test,mark_eq hm hj]

theorem passAt_formula (hm : 0 < m) (j : ℕ) : PassAt m j ↔
    (36*m^2)^(1296*m^4) * (2592*m^4).choose (mark m j) ≤
    2^(1152*m^2) * count (sizeIndex m) (1296*m^4) (mark m j) := by
  rw [PassAt,High,reference,amount,steps,size_eq hm,
    show (36*m^2)^2 = 1296*m^4 by ring,
    show 2*(1296*m^4) = 2592*m^4 by ring,
    show 32*(36*m^2) = 1152*m^2 by ring]

end
end Theory.KitaevPauli.Ring.Probe
