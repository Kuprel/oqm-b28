import MarkRunEnergy

/-!
# An energy increase forces an individual multiplicative jump
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.MarkRun
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter PathGap Central
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a r s t p q K x y α β d δ ε ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Real

theorem ratio_nonneg (n k j : ℕ) : 0 ≤ ratio n k j := by
  unfold ratio
  positivity

theorem grow (hd : 0 ≤ d) (hi : i ≤ j)
    (h : ∀ l, i ≤ l → l < j → ratio n k (l+1) ≤ exp d * ratio n k l) :
    ratio n k j ≤ exp ((j:ℝ)*d) * ratio n k i := by
  induction j, hi using Nat.le_induction with
  | base =>
    exact le_mul_of_one_le_left (ratio_nonneg _ _ _) (one_le_exp_iff.mpr (by positivity))
  | succ j hij ih =>
    have hh := ih fun l hh hl => h l hh (by omega)
    have ht := (h j hij (by omega)).trans (mul_le_mul_of_nonneg_left hh (exp_pos d).le)
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add]
    exact ht.trans_eq (by ring)

theorem force (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hz : densityE α = 0)
    (hb : β ∈ Ico α (1/2:ℝ)) (n : ℕ) (hd : d ∈ Icc 0 (densityE β))
    (ht : 25 ≤ ((n+3:ℕ):ℝ)*densityE β) :
    ∃ j, index n β ≤ j ∧ j < index n α ∧
      exp d * ratio n (steps n) j < ratio n (steps n) (j+1) := by
  by_contra! h
  have hg := grow hd.1 (index_anti n hb.1) h
  have he : (index n α:ℝ) ≤ steps n := by
    exact_mod_cast (index_lt n (transform_mem ha)).le
  have hh := hg.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right he hd.1)) (ratio_nonneg _ _ _))
  have hw := comparison ha hz hb hh
  have hx := mul_le_mul_of_nonneg_left hd.2 (show 0 ≤ ((n+3:ℕ):ℝ)^2 by positivity)
  have hu := mul_le_mul_of_nonneg_left ht (show 0 ≤ ((n+3:ℕ):ℝ) by positivity)
  linarith only [hw,hx,hu]

end
end Theory.KitaevPauli.Ring.MarkRun
