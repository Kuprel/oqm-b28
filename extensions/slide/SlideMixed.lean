import SlideAbsolute

/-!
# A uniform two-sided estimate for the insertion equation
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Slide
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix Walsh
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def fee (i : ℕ) (u : Vec n) (v : Vec (n+1)) := copyAt i (mark i u) ⬝ᵥ v
def diff (r : ℝ) (i : ℕ) (u : Vec n) (v : Vec (n+1)) :=
  r*baseAt i u v - 2*stepAt i u v + 2*fee i u v

variable {u : Vec n} {v : Vec (n+1)}

theorem mixed_ward (hi : i ≤ n) (hr : 0 < r)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0) :
    diff r i u v = (r-t)*(oddSlot i (direction n *ᵥ u) ⬝ᵥ v) := by
  have e : D r n *ᵥ u = (r-t) • (direction n *ᵥ u) := by
    rw [affine r t,add_mulVec,smul_mulVec,kernel hu,zero_add]
  have h : cost r i u ⬝ᵥ v = (r-t)*(oddSlot i (direction n *ᵥ u) ⬝ᵥ v) := by
    rw [← ward r hi,e,odd_scale,add_dotProduct,smul_dotProduct,
      ← symm_dot (site hr (n+1)).dsym,kernel hv,dotProduct_zero,zero_add,smul_eq_mul]
  simpa only [diff,baseAt,stepAt,fee,cost,add_dotProduct,sub_dotProduct,smul_dotProduct,
    smul_eq_mul] using h

theorem fee_nonneg (hi : i ≤ n) (hu : Good (D t n) u s) (hv : Good (D r (n+1)) v a) :
    0 ≤ fee i u v :=
  sum_nonneg fun j _ => mul_nonneg
    (copy_nonneg hi (mark_nonneg hu.nonneg i) j) (hv.nonneg j)

theorem mixed_bound (hi : i ≤ n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0) :
    |diff r i u v| ≤ (|r-t| * ((n:ℝ)+1))*baseAt i u v := by
  rw [mixed_ward hi hr hu hv,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (direction_full hi ht hr hu hv) (abs_nonneg _)

theorem step_lower (hi : i ≤ n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0) :
    (r-|r-t| * ((n:ℝ)+1))*baseAt i u v + 2*fee i u v ≤ 2*stepAt i u v := by
  have h := (le_abs_self _).trans (mixed_bound hi ht hr hu hv)
  unfold diff at h
  linarith only [h]

theorem step_simple (hi : i ≤ n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0) :
    (r-|r-t| * ((n:ℝ)+1))*baseAt i u v ≤ 2*stepAt i u v := by
  linarith only [fee_nonneg hi hu hv,step_lower hi ht hr hu hv]

end
end Theory.KitaevCut.Slide
