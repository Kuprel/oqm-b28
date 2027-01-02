import TiltedReturnsError

/-! Apply the finite sum bound to the discounted two-variable walk. -/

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

theorem scale_rows (ha : rows A d) (hd : 0 ≤ d) (hr : 0 ≤ r) (hh : r ≤ 1) :
    rows (r • A) d := by
  intro u
  simp only [Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (ha u) hr).trans (mul_le_of_le_one_left hd hh)

theorem norm_scale (hr : 0 ≤ r) (hh : r ≤ 1) (hn : 256 ≤ n) (ht : k ≤ (n+3)^2) :
    block (r • mat 0 n) k (singles n) ⬝ᵥ block (r • mat 0 n) k (singles n) ≤
    4001*(n+3:ℝ)^3 := by
  have hx := nonneg_singles n
  have ha := pos_mat le_rfl n
  have h0 := block_pos (scale_pos hr ha) hx k
  have hv := block_scale ha hx hr hh k
  refine (dotProduct_le_dotProduct_of_nonneg_left hv h0).trans ?_
  rw [dotProduct_comm]
  exact (dotProduct_le_dotProduct_of_nonneg_left hv (block_pos ha hx k)).trans
    (Escape.square_bound hn ht)

def amount (k : ℕ) (a b : ℝ) := 2*(a+b)*(2+4*k*(2*(a+b)))

theorem discounted (hk : 0 < k) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : k*(a-b)^2 ≤ 1)
    (hn : 256 ≤ n) (ht : k ≤ (n+3)^2) :
    singles n ⬝ᵥ (block (disc k a b • walk a b n) k (singles n) -
      block (disc k a b • mat 0 n) k (singles n)) ≤ amount k a b * (4001*(n+3:ℝ)^3) := by
  have hr := disc_nn hk ha hb
  have hh := disc_le ha hb k
  have hm : 0 ≤ 2*(a+b) := by positivity
  have h1 := scale_rows (mark_rows ha hb n) hm hr hh
  have h2 : rows (disc k a b • mark a b n)ᵀ (2*(a+b)) := by
    rw [transpose_smul]
    exact scale_rows (mark_cols ha hb n) hm hr hh
  have hs : (disc k a b • mat 0 n)ᵀ = disc k a b • mat 0 n := by
    rw [transpose_smul,symmetric]
  rw [walk,smul_add]
  refine le_trans (block_error hk (scale_pos hr (pos_mat le_rfl n)) hs
    (scale_pos hr (mark_nonneg ha hb n)) h1 h2 hm (nonneg_singles n) ?_) ?_
  · intro y
    rw [← smul_add,← walk]
    exact gap_form hk ha hb he y
  · unfold amount
    exact mul_le_mul_of_nonneg_left (norm_scale hr hh hn ht) (by positivity)

end
end Theory.KitaevPauli.Ring.TiltedReturns
