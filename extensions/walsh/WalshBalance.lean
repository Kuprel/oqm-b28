import WalshDifference

/-!
# The surviving entry of the two by two overlap matrix
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Walsh
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def doubleFlip (u : Vec n) (v : Vec (n+1)) := u ⬝ᵥ (T n *ᵥ added v)
def discrepancy (r : ℝ) (u : Vec n) (v : Vec (n+1)) :=
  boundary u v + |2*doubleFlip u v - r*reference u v|

variable {u : Vec n} {v : Vec (n+1)}

theorem doubleFlip_pos (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0) :
    0 < doubleFlip u v := by
  have hp := hu.pos (site ht n).neg (site ht n).conn
  have hq := hv.pos (site hr (n+1)).neg (site hr (n+1)).conn
  refine Finset.sum_pos (fun i _ => mul_pos (hp i) ?_) univ_nonempty
  rw [LogRatio.act_T]
  exact hq _

theorem top_square (hv : Good (D r (n+1)) v 0) :
    square r (kept v) = (2*r) • (T n *ᵥ added v) - r^2 • kept v := by
  obtain ⟨ha,hb⟩ := halves hv
  rw [square,← mulVec_mulVec,eq_neg_of_add_eq_zero_left ha,mulVec_neg,mulVec_smul,
    eq_sub_of_add_eq hb]
  module

theorem identity (ht : 0 < t) (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0) :
    (square r (kept v) - square t (kept v)) ⬝ᵥ u =
       r*(2*doubleFlip u v - r*reference u v) := by
  have h : square t (kept v) ⬝ᵥ u = 0 := by
    rw [square,← mulVec_mulVec,← symm_dot (site ht n).dsym,kernel hu,dotProduct_zero]
  rw [sub_dotProduct,h,sub_zero,top_square hv,sub_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,dotProduct_comm _ u,dotProduct_comm (kept v) u,
    doubleFlip,reference]
  ring

theorem balance (ht : 0 < t) (htr : t < r) (hr : r ≤ 1)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0) :
    r * |2*doubleFlip u v - r*reference u v| ≤ 8*(r-t)*(n+1:ℝ)*reference u v := by
  have h := square_bound (y := kept v) ht htr hr hu (fun i => hv.nonneg (Sum.inl i))
    (kept_below (ht.trans htr) hv)
  rw [identity ht hu hv,abs_mul,abs_of_pos (ht.trans htr),dotProduct_comm (kept v) u] at h
  exact h

theorem discrepancy_pos (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0) :
    0 < discrepancy r u v :=
  add_pos_of_pos_of_nonneg (boundary_pos ht hr hu hv) (abs_nonneg _)

theorem discrepancy_bound (ht : 0 < t) (htr : t < r) (hr : r ≤ 1)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0) :
    r^2 * discrepancy r u v ≤ 14*(r-t)*(n+1:ℝ)*reference u v := by
  have hc : r^2 ≤ r := by nlinarith [ht.trans htr]
  have hd := mul_le_mul_of_nonneg_right hc (abs_nonneg (2*doubleFlip u v - r*reference u v))
  unfold discrepancy
  linarith only [hd,relative_bound ht htr hr hu hv,balance ht htr hr hu hv]

end
end Theory.KitaevCut.Walsh
