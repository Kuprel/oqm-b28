import MeshRefine

/-!
# A monotone sequence of integer ratios bounding the zero set
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe.Mesh
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter KitaevBlock.Tilt
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

open MeasureTheory

theorem length_decreases (hm : 0 < m) (hk : 6*m ≤ k) :
    (good k).card * m ≤ (good m).card * k := by
  have hk0 : 0 < k := by omega
  have h := measureReal_mono (nested_cells hm hk) (ne_top_of_le_ne_top
    (by finiteness : volume (Icc (0:ℝ) 1) ≠ ⊤) (measure_mono (union_subset hm)))
  rw [union_length hm,union_length hk0,div_le_div_iff₀ (by positivity) (by positivity)] at h
  exact_mod_cast (show ((good k).card:ℝ) * m ≤ (good m).card * (k:ℝ) by linarith only [h])

theorem cover_anti (hm : 0 < m) : Antitone (fun j : ℕ => unionCells (6^j*m)) := by
  apply antitone_nat_of_succ_le
  intro i
  exact nested_cells (by positivity) (by rw [pow_succ]; exact le_of_eq (by ring))

theorem cover_exact (hm : 0 < m) :
    (⋂ j : ℕ, unionCells (6^j*m)) = zeroWindow := by
  ext α
  simp only [mem_iInter]
  constructor
  · intro ha
    obtain ⟨k,hk⟩ := eventually_atTop.1 (in_limit α)
    have ht : k ≤ 6^k*m :=
      (Nat.lt_pow_self (by decide : 1 < 6) (n := k)).le.trans
        (by simpa using Nat.mul_le_mul_left (6^k) hm)
    exact (hk _ ht).mp (ha k)
  · intro ha j
    have hs : 0 < 6^j*m := by positivity
    exact (union_window ha.1 hs).mpr (all_rows ha.1 ha.2 hs)

theorem sixfold (hm : 0 < m) : (good (6*m)).card ≤ 6*(good m).card := by
  apply Nat.le_of_mul_le_mul_right _ hm
  exact (length_decreases hm (le_refl (6*m))).trans_eq (by ring)

end
end Theory.KitaevPauli.Ring.Probe.Mesh
