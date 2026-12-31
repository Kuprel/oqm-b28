import ForwardStart

/-!
# Sharper growth for differences two and three
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevPauli.Ring.Forward
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem one_growth (n k : ℕ) (hk : 2 ≤ k) : 10 ≤ 3*R n k 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [R_one n 1]
    linarith only [R_one_min n 0,return_lower n]
  | succ k _ ih =>
    rw [R_one]
    linarith only [ih,D_nonneg n k 0]

theorem gain_two (n k : ℕ) :
    R n k 2 + 2*R n k 1 + k*D n k 0 ≤ R n (k+1) 2 := by
  obtain ⟨a,b,c,d,_,_,ha,_,_,_,_,_,p1,_⟩ := expand_D n k
  rw [R_two]
  linarith only [p1,ha]

theorem gain_three (n k : ℕ) (hk : 2 ≤ k) :
    R n k 3 + 2*R n k 2 ≤ R n (k+1) 3 := by
  obtain ⟨a,b,c,d,_,_,ha,_,hb,_,_,_,p1,p2,_⟩ := expand_D n k
  have he : 0 ≤ 2*(k:ℝ)-3 := by
    linarith only [show (2:ℝ) ≤ k by exact_mod_cast hk]
  have h := R_step n k 1
  norm_num at h
  linarith only [h,p2,congrArg (fun z => (2*(k:ℝ)-1)*z) p1,
    mul_nonneg he ha,hb,D_control n k]

theorem two_control (n k : ℕ) (hk : 1 ≤ k) : ((k:ℝ)-1)*R n k 1 ≤ R n k 2 := by
  induction k, hk using Nat.le_induction with
  | base => simp [R_empty n 2 (by decide : 1 < 2)]
  | succ k _ ih =>
    rw [R_one,Nat.cast_add_one]
    linarith only [ih,D_control n k,gain_two n k]

theorem three_control (n k : ℕ) (hk : 2 ≤ k) :
    ((k:ℝ)-1)*(k-2)*R n k 1 ≤ 2*R n k 3 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [R_empty n 3 (by decide : 2 < 3)]
  | succ k hk ih =>
    rw [R_one,Nat.cast_add_one]
    have he : 0 ≤ (k:ℝ)-1 := by linarith only [show (2:ℝ) ≤ k by exact_mod_cast hk]
    linarith only [ih,two_control n k (by omega),gain_three n k hk,
      mul_le_mul_of_nonneg_left (D_control n k) he]

theorem two_lower (n k : ℕ) (hk : 2 ≤ k) : 20*((k:ℝ)-1) ≤ 3*R n k 2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num; linarith only [R_two_start n]
  | succ k hk ih =>
    rw [Nat.cast_add_one]
    linarith only [ih,one_growth n k hk,gain_two n k,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (D_nonneg n k 0)]

theorem three_lower (n k : ℕ) (hk : 2 ≤ k) :
    20*((k:ℝ)-1)*(k-2) ≤ 3*R n k 3 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [R_empty n 3 (by decide : 2 < 3)]
  | succ k hk ih =>
    rw [Nat.cast_add_one]
    linarith only [ih,gain_three n k hk,two_lower n k hk]


end
end Theory.KitaevPauli.Ring.Forward
