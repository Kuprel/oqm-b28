import WeakBondPair

/-! A link with strength squared below twice the squared field excess cannot have a zero. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WeakBond
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h q : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap


theorem adjacent (idx : i < n) :
    spin n i * spin n (i+1) + spin n (i+1) * spin n i = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rw [OneField.first]; exact OneField.orthogonal n 0
    | succ i =>
      have e := ih (Nat.lt_of_succ_lt_succ idx)
      change (fromBlocks (spin n i) 0 0 (-(spin n i))) *
          fromBlocks (spin n (i+1)) 0 0 (-(spin n (i+1))) +
          fromBlocks (spin n (i+1)) 0 0 (-(spin n (i+1))) *
            fromBlocks (spin n i) 0 0 (-(spin n i)) =
          (0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
      erw [fromBlocks_multiply,fromBlocks_multiply,fromBlocks_add]
      simp [e,fromBlocks_zero]

theorem field_orth (idx : i < n) (v : V n) :
    (spin n i *ᵥ v) ⬝ᵥ (spin n (i+1) *ᵥ v) = 0 := by
  have e := twice _ _ (OneField.symm n i) (OneField.symm n (i+1)) v
  rw [adjacent idx,zero_mulVec,dotProduct_zero] at e
  linarith

theorem norm_bound (ht : 0 < t) (idx : i < n) (v : V n) :
    2*t^2 * (v ⬝ᵥ v) ≤ (link t 0 n i *ᵥ v) ⬝ᵥ (link t 0 n i *ᵥ v) := by
  have e := both ht idx v
  let z := link t 0 n i *ᵥ v
  let x := spin n i *ᵥ v
  let y := spin n (i+1) *ᵥ v
  have a := dot_self_nonneg (z - t • (x+y))
  have xy : x ⬝ᵥ y = 0 := field_orth idx v
  have xx : x ⬝ᵥ x = v ⬝ᵥ v := OneField.norm _ _
  have yy : y ⬝ᵥ y = v ⬝ᵥ v := OneField.norm _ _
  simp only [sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,add_dotProduct,
    dotProduct_add,smul_eq_mul,dotProduct_comm x z,dotProduct_comm y z,dotProduct_comm y x,
    xy,xx,yy] at a
  change 2*t^2 * (v ⬝ᵥ v) ≤ z ⬝ᵥ z
  have q : t * (v ⬝ᵥ v) ≤ z ⬝ᵥ x := e.1
  have r : t * (v ⬝ᵥ v) ≤ z ⬝ᵥ y := e.2
  linarith only [a,mul_le_mul_of_nonneg_left q ht.le,mul_le_mul_of_nonneg_left r ht.le]

theorem split (t h : ℝ) (n i : ℕ) :
    link t 0 n i = link t h n i + h • skip n i := by
  rw [link,link]
  module

theorem needed (ht : 0 < t) (idx : i < n) (hv : Good (link t h n i) v 0) :
    2*t^2 ≤ h^2 := by
  have e := norm_bound ht idx v
  have z : (skip n i *ᵥ v) ⬝ᵥ (skip n i *ᵥ v) = 1 := by
    rw [← symm_dot (skip_symm n i),mulVec_mulVec,skip_square,one_mulVec,hv.unit]
  rw [split t h,add_mulVec,hv.eig,zero_smul,zero_add,smul_mulVec,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,z,hv.unit] at e
  linarith only [e]

end
end Theory.KitaevCut.WeakBond
