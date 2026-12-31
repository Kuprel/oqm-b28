import ForwardFour

/-!
# Strict positivity at the fifth index

The cumulative bound controls the loss from the unmarked returns.
The cubic bound controls paths with one extra choice.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevPauli.Ring.Forward
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem step_five (n k : ℕ) (hk : 5 ≤ k) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 2*(k:ℝ)*(k-1) ∧
    12*(R n (k+1) 5 - R n k 5) ≥
      24*R n k 4 + 12*R n k 3 - k*((k:ℝ)-1)*(k-2)*(k+3)*D n k 0 -
      36*k*((k:ℝ)-1)*(k-2) + 12*(k-6)*(k-2)*b := by
  obtain ⟨a,b,c,d,_,_,_,ua,hb,ub,hc,hd,_,_,p3,p4⟩ := expand_D n k
  rw [mul_one] at ub ua
  refine ⟨b,hb,ub,?_⟩
  have h := R_step n k 3
  norm_num at h
  have ht : (5:ℝ) ≤ k := by exact_mod_cast hk
  have he : 0 ≤ ((k:ℝ)-1)*(k-2) :=
    mul_nonneg (by linarith only [ht]) (by linarith only [ht])
  have hf : 0 ≤ 4*(k:ℝ)-15 := by linarith only [ht]
  linarith only [h,p4,congrArg (fun z => (2*(k:ℝ)-3)*z) p3,hd,
    mul_le_mul_of_nonneg_left ua he,mul_nonneg hf hc]

theorem five_at_six (n : ℕ) : 100 ≤ 3*R n 6 5 := by
  obtain ⟨b,_,ub,h⟩ := step_five n 5 (by decide)
  have hr := three_lower n 5 (by decide)
  norm_num at h ub hr
  linarith only [hr,h,ub,four_at_five n,R_five_start n,D_le n 5]

theorem gain_at_six (n : ℕ) : R n 6 5 < R n 7 5 := by
  obtain ⟨b,_,_,h⟩ := step_five n 6 (by decide)
  have hr := three_lower n 6 (by decide)
  norm_num at h hr
  linarith only [hr,h,four_at_six n,D_le n 6]

theorem five_control (n k : ℕ) (hk : 6 ≤ k) :
    18*R n k 4 - 36*k*((k:ℝ)-1)*(k-2) ≤ 12*(R n (k+1) 5 - R n k 5) := by
  obtain ⟨b,hb,_,h⟩ := step_five n k (by omega)
  have ht : (6:ℝ) ≤ k := by exact_mod_cast hk
  have he : 0 ≤ ((k:ℝ)-1)*(k-2)*(k+3) :=
    mul_nonneg (mul_nonneg (by linarith only [ht]) (by linarith only [ht])) (by positivity)
  have hf : 0 ≤ ((k:ℝ)-6)*(k-2)*b :=
    mul_nonneg (mul_nonneg (by linarith only [ht]) (by linarith only [ht])) hb
  linarith only [h,hf,three_control n k (by omega),four_control n k (by omega),
    mul_le_mul_of_nonneg_left (D_control n k) he]

theorem gain_five (n k : ℕ) (hk : 6 ≤ k) : R n k 5 < R n (k+1) 5 := by
  rcases hk.eq_or_lt with he|hs
  · rw [← he]
    exact gain_at_six n
  have ht : (7:ℝ) ≤ k := by exact_mod_cast (show 7 ≤ k by omega)
  have h : 0 < ((k:ℝ)-1)*(k-2)*(4*k-27) :=
    mul_pos (mul_pos (by linarith only [ht]) (by linarith only [ht])) (by linarith only [ht])
  linarith only [h,four_lower n k hk,five_control n k hk]

theorem five_positive (n k : ℕ) (hk : 5 ≤ k) : 0 < R n k 5 := by
  rcases hk.eq_or_lt with he|hs
  · rw [← he]
    linarith only [R_five_start n]
  have hl : 6 ≤ k := by omega
  clear hk hs
  induction k, hl using Nat.le_induction with
  | base => linarith only [five_at_six n]
  | succ k hk ih => exact lt_trans ih (gain_five n k hk)


end
end Theory.KitaevPauli.Ring.Forward
