import TiltedReturnsCells

/-! Express the discounted matrix sum through the singleton polynomials. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.TiltedReturns
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open Insertions
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}
variable {a b r t : ℝ}

def extra (a b : ℝ) (n m : ℕ) := plug a b (rest (ends n m)) / (n+3:ℝ)^(m+1)

theorem extra_nn (ha : 0 ≤ a) (hb : 0 ≤ b) (n m : ℕ) : 0 ≤ extra a b n m :=
  div_nonneg (plug_pos ha hb _) (by positivity)

theorem plain_zero (n : ℕ) : walk 0 0 n = mat 0 n := by
  have hh : mark 0 0 n = 0 := by ext; simp [mark,gain,stay]
  rw [walk,hh,add_zero]

theorem block_eval (a b r : ℝ) (n k : ℕ) :
    singles n ⬝ᵥ block (r • walk a b n) k (singles n) =
    ∑ m ∈ Finset.range k, r^m*(plug b a (ends n m) / (n+3:ℝ)^m) := by
  rw [block,dotProduct_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [_root_.smul_pow,smul_mulVec,dotProduct_smul,smul_eq_mul,returns_eq]

theorem block_diff (a b r : ℝ) (n k : ℕ) :
    singles n ⬝ᵥ (block (r • walk a b n) k (singles n) - block (r • mat 0 n) k (singles n)) =
    (n+3:ℝ)*∑ m ∈ Finset.range k, r^m*extra b a n m := by
  rw [dotProduct_sub,← plain_zero,block_eval,block_eval,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [extra,rest_plug,pow_succ]
  field_simp

theorem disc_switch (k : ℕ) (a b : ℝ) : disc k b a = disc k a b := by
  rw [disc,disc,scaleAt,scaleAt,mul_comm (1+b)]

theorem weighted_extra (hk : 0 < k) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : k*(a-b)^2 ≤ 1)
    (hn : 256 ≤ n) (ht : k ≤ (n+3)^2) :
    (∑ m ∈ Finset.range k, (disc k a b)^m*extra a b n m) ≤ 4001*amount k a b*(n+3:ℝ)^2 := by
  have he' : k*(b-a)^2 ≤ 1 := by rwa [sub_sq_comm]
  have h := discounted hk hb ha he' hn ht
  rw [block_diff,disc_switch,show amount k b a = amount k a b by rw [amount,amount,add_comm b]] at h
  apply le_of_mul_le_mul_left _ (show 0 < (n+3:ℝ) by positivity)
  linarith only [h]

end
end Theory.KitaevPauli.Ring.TiltedReturns
