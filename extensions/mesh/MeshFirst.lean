import MeshLength

/-!
# The first failed row localizes any positive density
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe.Mesh
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter KitaevBlock.Tilt
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

def FirstFail (m : ℕ) (α : ℝ) :=
  0 < m ∧ ¬ PassNear m α ∧ ∀ k, 0 < k → k < m → PassNear k α

theorem first_iff (ha : α ∈ Icc (11/24:ℝ) (1/2)) :
    (∃ m, FirstFail m α) ↔ 0 < densityE α := by
  classical
  constructor
  · rintro ⟨m,hm,hf,_⟩
    exact (density_nonneg (window_mem ha)).lt_of_ne
      (fun he => hf (all_rows ha he.symm hm))
  · intro he
    obtain ⟨k,hk,h⟩ := fail_large ha he
    have ex : ∃ m, 0 < m ∧ ¬ PassNear m α := ⟨k,hk,h k le_rfl⟩
    refine ⟨Nat.find ex,(Nat.find_spec ex).1,(Nat.find_spec ex).2,fun j hj hjm => ?_⟩
    by_contra hf
    exact Nat.find_min ex hjm ⟨hj,hf⟩

theorem first_size (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hf : FirstFail m α) :
    3 ≤ m := by
  have hh := failure_size (sample_mem hf.1 (closest_le ha.1 m))
    (mt (passAt_iff hf.1 (closest_le ha.1 m)).mpr hf.2.1)
  rw [size_eq hf.1] at hh
  by_contra! h
  have h1 : m^2 ≤ 2^2 := Nat.pow_le_pow_left (by omega) _
  omega

theorem first_bounds (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hf : FirstFail m α) :
    9/(800*(m:ℝ)^2) < densityE α ∧ densityE α < 81/(200*((m:ℝ)-1)^2) := by
  have hm := first_size ha hf
  have h1 : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have h2 := pass_row ha (by omega : 0 < m-1) (hf.2.2 _ (by omega) (by omega))
  rw [Nat.cast_sub (by omega), Nat.cast_one] at h2
  have h3 : 0 < (m:ℝ)-1 := by linarith
  rw [div_lt_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
  constructor <;> linarith only [h2,fail_row ha hf.1 hf.2.1]

theorem first_bracket (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hf : FirstFail m α) :
    9/(800*(m:ℝ)^2) < densityE α ∧ densityE α < 43*(9/(800*(m:ℝ)^2)) := by
  obtain ⟨h1,h2⟩ := first_bounds ha hf
  refine ⟨h1,?_⟩
  have hm : 0 < (m:ℝ) := by exact_mod_cast hf.1
  rw [← mul_div_assoc]
  rcases le_or_gt 12 m with h|h
  · have h3 : (12:ℝ) ≤ m := by exact_mod_cast h
    have h4 : 0 < (m:ℝ)-1 := by linarith
    apply h2.trans_le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [sub_nonneg.mpr h3,sq_nonneg ((m:ℝ)-12)]
  · have h3 : (m:ℝ) ≤ 11 := by exact_mod_cast (show m ≤ 11 by omega)
    have h4 : densityE α ≤ 1/288 := by
      apply (density_upper (window_mem ha)).trans
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha.1)
        (show 0 ≤ 13/24-α by linarith only [ha.2])]
    apply h4.trans_lt
    rw [lt_div_iff₀ (by positivity)]
    nlinarith only [pow_le_pow_left₀ hm.le h3 2]

theorem first_tail (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hf : FirstFail m α) (hk : 6*m ≤ k) :
    ¬ PassNear k α := fun h => hf.2.1 (descend ha hf.1 hk h)

end
end Theory.KitaevPauli.Ring.Probe.Mesh
