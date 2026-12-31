import ForwardGain

/-!
# A lower bound at the fourth positive index

The term involving exactly one extra move can have the wrong sign at
lengths four and five. Its absolute size is controlled by counting the
two extra choices per site. From length six onward there is no such loss.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevPauli.Ring.Forward
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem step_four (n k : ℕ) (hk : 4 ≤ k) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 2*k ∧
    10*R n k 3 + 3*((k:ℝ)-1)*(k-6)*a ≤ 6*(R n (k+1) 4 - R n k 4) := by
  obtain ⟨a,b,c,d,_,_,ha,ua,hb,_,hc,_,_,p2,p3,_⟩ := expand_D n k
  rw [mul_one] at ua
  refine ⟨a,ha,ua,?_⟩
  have h := R_step n k 2
  norm_num at h
  have ht : (4:ℝ) ≤ k := by exact_mod_cast hk
  have he : 0 ≤ ((k:ℝ)-1)*(k+4) :=
    mul_nonneg (by linarith only [ht]) (by positivity)
  have hf : 0 ≤ 3*(k:ℝ)-8 := by linarith only [ht]
  linarith only [h,p3,congrArg (fun z => ((k:ℝ)-1)*z) p2,hc,
    mul_le_mul_of_nonneg_left (D_control n k) he,mul_nonneg hf hb,
    two_control n k (by omega),three_control n k (by omega)]

theorem gain_four (n k : ℕ) (hk : 6 ≤ k) :
    5*R n k 3 ≤ 3*(R n (k+1) 4 - R n k 4) := by
  obtain ⟨a,ha,_,h⟩ := step_four n k (by omega)
  have ht : (6:ℝ) ≤ k := by exact_mod_cast hk
  have he : 0 ≤ ((k:ℝ)-1)*(k-6) :=
    mul_nonneg (by linarith only [ht]) (sub_nonneg.mpr ht)
  linarith only [h,mul_nonneg he ha]

theorem four_at_five (n : ℕ) : 320 ≤ 3*R n 5 4 := by
  obtain ⟨a,_,ua,h⟩ := step_four n 4 (by decide)
  have hr := three_lower n 4 (by decide)
  norm_num at h ua hr
  linarith only [hr,h,ua,R_four_start n]

theorem four_at_six (n : ℕ) : 220 ≤ R n 6 4 := by
  obtain ⟨a,_,ua,h⟩ := step_four n 5 (by decide)
  have hr := three_lower n 5 (by decide)
  norm_num at h ua hr
  linarith only [hr,h,ua,four_at_five n]

theorem four_control (n k : ℕ) (hk : 4 ≤ k) :
    ((k:ℝ)-1)*(k-2)*(k-3)*R n k 1 ≤ 6*R n k 4 := by
  have a (j : ℕ) (hj : 6 ≤ j) :
      ((j:ℝ)-1)*(j-2)*(j-3)*R n j 1 ≤ 6*R n j 4 := by
    induction j,hj using Nat.le_induction with
    | base =>
      have h := R_one_max n 6
      norm_num at h ⊢
      linarith only [h,four_at_six n]
    | succ j hj ih =>
      rw [R_one,Nat.cast_add_one]
      have ht : (6:ℝ) ≤ j := by exact_mod_cast hj
      have he : 0 ≤ ((j:ℝ)-1)*(j-2) :=
        mul_nonneg (by linarith only [ht]) (by linarith only [ht])
      linarith only [ih,gain_four n j hj,three_control n j (by omega),
        mul_le_mul_of_nonneg_left (D_control n j) he]
  by_cases h : 6 ≤ k
  · exact a k h
  have ht := R_one_max n k
  interval_cases k <;> norm_num at ht ⊢
  · linarith only [ht,R_four_start n]
  linarith only [ht,four_at_five n]

theorem four_lower (n k : ℕ) (hk : 6 ≤ k) :
    18*((k:ℝ)-1)*(k-2)*(k-3) ≤ 5*R n k 4 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num; linarith only [four_at_six n]
  | succ k hk ih =>
    rw [Nat.cast_add_one]
    have ht : (6:ℝ) ≤ k := by exact_mod_cast hk
    have he : 0 ≤ ((k:ℝ)-1)*(k-2) :=
      mul_nonneg (by linarith only [ht]) (by linarith only [ht])
    linarith only [ih,gain_four n k hk,three_lower n k (by omega),he]

theorem four_positive (n k : ℕ) (hk : 4 ≤ k) : 0 < R n k 4 := by
  have ht : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 < ((k:ℝ)-1)*(k-2)*(k-3)*R n k 1 := by
    apply mul_pos
    · exact mul_pos (mul_pos (by linarith only [ht]) (by linarith only [ht]))
        (by linarith only [ht])
    linarith only [one_growth n k (by omega)]
  linarith only [hl,four_control n k hk]


end
end Theory.KitaevPauli.Ring.Forward
