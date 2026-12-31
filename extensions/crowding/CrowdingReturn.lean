import CrowdingCount

/-!
# A growing number of integer violations would be necessary
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Crowding
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {u v : Vec n} {x y w d g M : ℝ}

open scoped Classical

def bad (n k m : ℕ) :=
  (range (2*k+1)).filter (Loss n k (allowance m n))

def charge (k L : ℕ) := L^2 * (Nat.log 2 k + 1)

theorem log_upper (hk : 0 < k) :
    Real.log k ≤ ((Nat.log 2 k:ℝ)+1) := by
  have h : (k:ℝ) < 2^(Nat.log 2 k + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) k
  refine (Real.log_le_log (by positivity) h.le).trans ?_
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

theorem transfer (hk : 3 ≤ k) {B L : ℕ} (hB : c ≤ B)
    (h : (k:ℝ) ≤ c*(L:ℝ)^2 * Real.log k) : k ≤ B * charge k L := by
  have hz : 0 ≤ Real.log k :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have he := h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right hB (sq_nonneg (L:ℝ)))
    (log_upper (show 0 < k by omega)) hz (by positivity))
  rw [mul_assoc] at he
  unfold charge
  exact_mod_cast he

theorem common (hn : 0 < n) (ha : 0 < a) (hab : a < b)
    (he : ∀ t ∈ Ioo a b, ∀ᶠ k in atTop, (allowance m n:ℝ)+1 < excess n k t) :
    ∃ B : ℕ, ∀ᶠ k in atTop, k ≤ B * charge k (bad n k m).card := by
  obtain ⟨x,y,hx,hxy,_,h⟩ := uniform hn ha hab he
  obtain ⟨c,_,hcount⟩ := abundant hn (ha.trans hx) hxy
  obtain ⟨B,hB⟩ := exists_nat_ge c
  refine ⟨B,?_⟩
  filter_upwards [h,eventually_ge_atTop 3] with k hk hk'
  apply transfer hk' hB
  refine hcount k _ _ hk' (fun i hi =>
    Nat.le_of_lt_succ (mem_range.mp (Finset.mem_filter.mp hi).1)) hk ?_
  intro t ht
  obtain ⟨i,hi,hl,hw⟩ := heavy ((ha.trans hx).trans_le ht.1) (hk t ht)
  exact ⟨i,Finset.mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),hl⟩,hw⟩

theorem necessary (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (m : ℕ) :
    ∀ᶠ n in atTop, ∃ B : ℕ, ∀ᶠ k in atTop, k ≤ B * charge k (bad n k m).card := by
  obtain ⟨y,r,hs⟩ := stretch hp fail
  filter_upwards [intervals hs hs.2.1 m,eventually_gt_atTop 0] with n h hn
  obtain ⟨a,b,ha,hab,_,he⟩ := h
  exact common hn ((rootLimit_mem.1.trans_lt hs.1).trans_le ha) hab he

theorem single (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (m : ℕ) (test : ∃ᶠ n in atTop, ∀ B : ℕ, ∃ᶠ k in atTop,
      B * charge k (bad n k m).card < k) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra h
  obtain ⟨n,hn,B,hB⟩ := (test.and_eventually (necessary hp h m)).exists
  obtain ⟨k,hk,he⟩ := ((hn B).and_eventually hB).exists
  exact hk.not_ge he

end
end Theory.KitaevCut.Crowding
