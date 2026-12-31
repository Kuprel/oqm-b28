import DuoDeficit

/-!
# An explicit loss in every positive pair of indices
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Duo
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Polynomial

theorem ends_zero (n : ℕ) : ends n 0 = ((n+3:ℕ):Two) := by
  simp [ends,build,targets_point]

theorem loss_starts (n k : ℕ) : ∃ f : Two,
    lossPoly n (k+1) = ((n+3:ℕ):Two) * ceiling n k + f := by
  induction k with
  | zero =>
    exact ⟨0,by rw [lossPoly,lossPoly,ends_zero,ceiling,pow_zero]; ring⟩
  | succ k ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨row n * f + ((2^(n+2):ℕ):Two) * ends n (k+1),?_⟩
    rw [lossPoly,hf,ceiling,ceiling,pow_succ' (row n)]
    ring

theorem deficit (n k i j : ℕ) :
    entry n (k+1) (i+1) (j+1) + (n+3) * bin2 n k i j ≤ bin2 n (k+1) (i+1) (j+1) := by
  obtain ⟨f,hf⟩ := loss_starts n k
  rw [missing_entry,hf,← ceiling_coeff,cell,cell,coeff_add,coeff_add,coeff_natCast_mul,
    coeff_natCast_mul,Nat.cast_id]
  omega

theorem strict_cell (n : ℕ) (hi : i ≤ k) (hj : j ≤ k) :
    entry n (k+1) (i+1) (j+1) < bin2 n (k+1) (i+1) (j+1) := by
  have h : 0 < bin2 n k i j := by
    have hu := Nat.choose_pos hi
    have hv := Nat.choose_pos hj
    unfold bin2
    positivity
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) h))
    (deficit n k i j)

theorem cutoff_x (n k j : ℕ) (h : k < i) : entry n k i j = 0 := by
  have hh := cell_bound n k i j
  simpa [bin2,Nat.choose_eq_zero_of_lt h] using hh

theorem cutoff_y (n k i : ℕ) (h : k < j) : entry n k i j = 0 := by
  have hh := cell_bound n k i j
  simpa [bin2,Nat.choose_eq_zero_of_lt h] using hh

end
end Theory.KitaevPauli.Ring.Duo
