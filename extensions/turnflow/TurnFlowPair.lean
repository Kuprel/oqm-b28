import KinkSquareTest

/-!
# A mixed identity involving only the branch with the new bit occupied
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.TurnFlow
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {u y w : V n} {v : V (n+1)} {K c b : ℝ}


open Turn KinkSquare


def reversePin (r : ℝ) (x : V n) : V n :=
  D r n *ᵥ x + (2:ℝ) • (T n *ᵥ x)

def flux (x : V n) : V n := reversePin 0 (D 0 n *ᵥ x)

theorem transpose (hr : 0 < r) (x y : V n) :
    x ⬝ᵥ reversePin r y = reversePin r x ⬝ᵥ y := by
  unfold reversePin
  rw [dotProduct_add,dotProduct_smul,symm_dot (site hr n).dsym,
    symm_dot (site hr n).tsym,add_dotProduct,smul_dotProduct]

theorem shift (r : ℝ) (x : V n) :
    reversePin r x = reversePin 0 x + r • (direction n *ᵥ x) := by
  unfold reversePin
  rw [affine r 0,sub_zero,add_mulVec,smul_mulVec,add_right_comm]

theorem apply_twice (hu : Good (D t n) u 0) :
    direction n *ᵥ (D 0 n *ᵥ u) = (-(t*((n:ℝ)+1))) • u := by
  have h : D 0 n *ᵥ u = -(t • (direction n *ᵥ u)) :=
    neg_eq_iff_eq_neg.mp (free_root hu)
  rw [h,mulVec_neg,mulVec_smul,mulVec_mulVec,direction_sq,smul_mulVec,one_mulVec,
    smul_smul,neg_smul]

theorem branch (hv : Good (D r (n+1)) v 0) : reversePin r (added v) = r • kept v :=
  (halves hv).2

theorem product (hr : 0 < r) (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0) :
    flux u ⬝ᵥ added v = r*t * (((n:ℝ)+1) * (u ⬝ᵥ added v) -
      ((direction n *ᵥ u) ⬝ᵥ kept v)) := by
  have h := transpose hr (D 0 n *ᵥ u) (added v)
  rw [branch hv,shift,apply_twice hu,smul_smul,dotProduct_smul,add_dotProduct,
    smul_dotProduct,smul_eq_mul,smul_eq_mul] at h
  have he : D 0 n *ᵥ u = -(t • (direction n *ᵥ u)) :=
    neg_eq_iff_eq_neg.mp (free_root hu)
  change r * ((D 0 n *ᵥ u) ⬝ᵥ kept v) = flux u ⬝ᵥ added v + _ at h
  rw [he,neg_dotProduct,smul_dotProduct,smul_eq_mul] at h
  linarith only [h]

theorem increment (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0) :
    (r-t) * (flux u ⬝ᵥ added v) =
      r*t * (((n:ℝ)+1)*(r-t)+r) * (u ⬝ᵥ added v) := by
  rw [product hr hu hv]
  linear_combination -(r*t) * gap_pair ht hu hv

theorem rise (ht : 0 < t) (htr : t < r)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0) :
    r*t*((n:ℝ)+1) * (u ⬝ᵥ added v) < flux u ⬝ᵥ added v := by
  have hr := ht.trans htr
  rw [product hr hu hv]
  rw [mul_assoc (r*t)]
  apply mul_lt_mul_of_pos_left _ (mul_pos hr ht)
  linarith only [rising_pair ht htr hu hv]

end
end Theory.KitaevCut.TurnFlow
