import VoterMany

/-!
# Simultaneous reversals at a positive fraction of all positions and indices
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Voter
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Polynomial
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

open PathGap Central Frontier Probe Growth

/-- We only count indices from 2 to one sixth of the length. -/
def reversals (n d : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 2 (steps n / 6), (late n (free n) (2*d) (j-2)).card

theorem free_steps (n : ℕ) : free n + 1 = steps n := free_length n

theorem row_size (m : ℕ) (hm : 0 < m) (hi : 0 < i) : 2 ≤ mark m i := by
  have h : 0 < m^3*i := by positivity
  rw [mark,mul_assoc]
  omega

theorem row_positions (n : ℕ) (hl : 2 ≤ j) (hu : j ≤ steps n)
    (hv : ¬ Quiet n (steps n) (2*d) j) :
    steps n < 8*d*(late n (free n) (2*d) (j-2)).card := by
  have he : j-2+2 = j := Nat.sub_add_cancel hl
  have h := many_positions (k := free n) (j := j-2) (d := 2*d) n
    (by rw [he,free_steps]; exact hu) (by rw [he,free_steps]; exact hv)
  rwa [free_steps,← mul_assoc 4,show 4*2 = 8 by rfl] at h

theorem span_lower (hd : 4 ≤ d) (hm : 8*d ≤ m) (i : ℕ) :
    steps (sizeIndex m) ≤ 12*d*(Finset.Icc (mark m i) (mark m (i+m/d))).card := by
  have h : m < (m/d+1)*d :=
    (Nat.div_lt_iff_lt_mul (show 0 < d by omega)).mp (Nat.lt_succ_self _)
  rw [add_mul,one_mul] at h
  have h' : m ≤ 2*((m/d)*d) := by omega
  have hlt := Nat.mul_le_mul_left (6*(216*m^3)) h'
  rw [← Growth.span (show 0 < m by omega),Nat.card_Icc]
  apply le_trans (b := 12*d*(mark m (i+m/d)-mark m i))
  · rw [mark,mark,mark,Nat.mul_add,Nat.add_sub_cancel_left]
    convert hlt using 1 <;> ring
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.le_succ _) _)

theorem row_reversals (hd : 4 ≤ d) (hm : 8*d ≤ m) (h : Run m d i) :
    steps (sizeIndex m)^2 < 96*d^2*reversals (sizeIndex m) d := by
  let n := sizeIndex m
  let I := Finset.Icc (mark m i) (mark m (i+m/d))
  let f (j : ℕ) := (late n (free n) (2*d) (j-2)).card
  have hlow := row_size m (by omega) h.1
  have hup : 6*mark m (i+m/d) ≤ steps n :=
    small_mark (by omega) (h.2.1.le.trans (extent_le m))
  have hsub : I ⊆ Finset.Icc 2 (steps n / 6) := by
    intro j hj
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hne : I.Nonempty :=
    ⟨_,Finset.left_mem_Icc.mpr (mark_mono m (Nat.le_add_right _ _))⟩
  have each (j : ℕ) (hj : j ∈ I) : steps n < 8*d*f j := by
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hj
    exact row_positions n (by omega) (by omega) (h.2.2.1 j ha hb)
  have ha := Finset.sum_lt_sum_of_nonempty hne each
  rw [Finset.sum_const,smul_eq_mul,← Finset.mul_sum] at ha
  have hb : ∑ j ∈ I, f j ≤ reversals n d :=
    Finset.sum_le_sum_of_subset hsub
  calc
    steps n^2 = steps n * steps n := sq _
    _ ≤ 12*d*I.card*steps n := Nat.mul_le_mul_right _ (span_lower hd hm i)
    _ = 12*d*(I.card*steps n) := mul_assoc _ _ _
    _ < 12*d*(8*d*(∑ j ∈ I, f j)) := Nat.mul_lt_mul_of_pos_left ha (by omega)
    _ ≤ 12*d*(8*d*reversals n d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
    _ = 96*d^2*reversals n d := by ring

end
end Theory.KitaevPauli.Ring.Voter
