import TiltedReturnsVector

/-! Bounds obtained by stopping at either the first or the last extra step. -/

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

theorem positive_add (ha : Positive A) (hb : Positive B) : Positive (A+B) :=
  fun u v => add_nonneg (ha u v) (hb u v)

theorem block_join (A B : Table n) (x : Config n → ℝ) (k : ℕ) :
    block (A+B) (k+1) x - block A (k+1) x =
    B *ᵥ block (A+B) k x + A *ᵥ (block (A+B) k x - block A k x) := by
  rw [block_step,block_step,add_mulVec,mulVec_sub]
  abel

theorem block_split (A B : Table n) (x : Config n → ℝ) (k : ℕ) :
    block (A+B) (k+1) x - block A (k+1) x =
    B *ᵥ block A k x + (A+B) *ᵥ (block (A+B) k x - block A k x) := by
  rw [block_join,add_mulVec,mulVec_sub B]
  abel

theorem first_piece (ha : Positive A) (hb : Positive B) (hx : 0 ≤ x) (k : ℕ) :
    block (A+B) k x - block A k x ≤ block A k (B *ᵥ block (A+B) k x) := by
  induction k with
  | zero => simp [block_zero]
  | succ k ih =>
    rw [block_join]
    have hu := order_vec hb (block_mono (positive_add ha hb) hx k)
    refine le_trans ?_ (block_vec ha hu (k+1))
    rw [block_step]
    exact add_le_add le_rfl (order_vec ha ih)

theorem last_piece (ha : Positive A) (hb : Positive B) (hx : 0 ≤ x) (k : ℕ) :
    block (A+B) k x - block A k x ≤ block (A+B) k (B *ᵥ block A k x) := by
  induction k with
  | zero => simp [block_zero]
  | succ k ih =>
    rw [block_split]
    have hu := order_vec hb (block_mono ha hx k)
    refine le_trans ?_ (block_vec (positive_add ha hb) hu (k+1))
    rw [block_step]
    exact add_le_add le_rfl (order_vec (positive_add ha hb) ih)

theorem sandwich (ha : Positive A) (he : Aᵀ = A) (hb : Positive B) (hx : 0 ≤ x) (k : ℕ) :
    x ⬝ᵥ (block (A+B) k x - block A k x) ≤
      block A k x ⬝ᵥ B *ᵥ (block A k x + block (A+B) k (B *ᵥ block A k x)) := by
  refine le_trans (dotProduct_le_dotProduct_of_nonneg_left (first_piece ha hb hx k) hx) ?_
  rw [block_adj,he]
  refine dotProduct_le_dotProduct_of_nonneg_left (order_vec hb ?_) (block_pos ha hx k)
  have h := sub_le_iff_le_add.mp (last_piece ha hb hx k)
  rw [add_comm (block _ _ _)] at h
  exact h

end
end Theory.KitaevPauli.Ring.TiltedReturns
