import TiltMove

/-!
# An upper bound for the sum of translates, with a positive boundary remainder
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevBlock.Tilt
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σz)
open Surface Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {m n d : ℕ} {a b l h c r s t u z α β : ℝ}

theorem local_step (k : ℕ) (hk : 1 ≤ k) (α : ℝ) :
    lineSq (k+2) α =
      back (lineSq (k+1) α - front 1 (lineSq k α)) 1 + front 1 (lineSq (k+1) α) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [step k,add_sub_cancel_right,band_back,step (k+1),step k]

theorem grow (n d : ℕ) (α : ℝ) :
    lineSq (n+2+d+1) α =
      move 1 (band n α) (d+1) 0 + front 1 (lineSq (n+2+d) α) := by
  induction d with
  | zero => rw [move,move,band_back]; exact step (n+1) α
  | succ d ih =>
    change lineSq (n+2+d+2) α =
      move 1 (band n α) (d+2) 0 + front 1 (lineSq (n+2+d+1) α)
    rw [local_step (n+2+d) (by omega) α,ih,add_sub_cancel_right,move]
    rfl

theorem front_range (m : ℕ) (A : ℕ → Register n) :
    ∑ i ∈ Finset.range m, front 1 (A i) = front 1 (∑ i ∈ Finset.range m, A i) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    ext i j
    simp [front_apply]
  | succ m ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,front_add]

theorem sum_band (n d : ℕ) (α : ℝ) :
    ∑ i ∈ Finset.range (d+1), move 1 (band n α) d i ≤ lineSq (n+2+d) α := by
  induction d with
  | zero =>
    rw [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add]
    change band n α ≤ lineSq (n+2) α
    rw [step]
    apply le_add_of_nonneg_right
    have h := front_mono (square_nonneg (block_herm (n+1) α))
    have hz : front 1 (0 : Register (n+2)) = 0 := by ext i j; simp [front_apply]
    rw [hz] at h
    exact h
  | succ d ih =>
    change ∑ i ∈ Finset.range (d+1+1), move 1 (band n α) (d+1) i ≤ lineSq (n+2+d+1) α
    rw [Finset.sum_range_succ',grow]
    simp only [move,front_range]
    rw [add_comm (front 1 _)]
    exact add_le_add le_rfl (front_mono ih)

end
end Theory.KitaevBlock.Tilt
