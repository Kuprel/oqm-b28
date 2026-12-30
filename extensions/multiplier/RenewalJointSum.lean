import RenewalCrossMatrix

/-!
# Collecting the two orders in a product of multipliers

A bijection of four indices identifies the disjoint product. For
the overlap the two additional indices come from the responses,
leaving a matrix on the prefix and suffix coordinates.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Galerkin Matrix Transfer
noncomputable section

variable {I J : Type}

def arrange (I J : Type) : (I × I) × (J × J) ≃ (I × J) × (I × J) where
  toFun t := ((t.1.1,t.2.2),(t.1.2,t.2.1))
  invFun v := ((v.1.1,v.2.1),(v.2.2,v.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

def interlace (I J : Type) :
    (I × I) × (J × J) × (I × J) ≃ (I × J) × (I × J) × (I × J) where
  toFun t := ((t.2.2.1,t.2.1.2),(t.1.2,t.2.2.2),(t.1.1,t.2.1.1))
  invFun v := ((v.2.2.1,v.2.1.1),(v.2.2.2,v.1.2),(v.1.1,v.2.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I] [Fintype J]

theorem sum_arrange (Y : Matrix I I ℝ) (H : Matrix J J ℝ) (hy : Yᵀ = Y)
    (N : I × J → I × J → ℝ) :
    (∑ i : I × I, ∑ j : J × J, Y i.2 i.1 * H j.2 j.1 * N (i.1,j.2) (i.2,j.1)) =
    ∑ x, ∑ y, tensors Y H x y * N x y := by
  let f (t : (I × I) × J × J) :=
    Y t.1.2 t.1.1 * H t.2.2 t.2.1 * N (t.1.1,t.2.2) (t.1.2,t.2.1)
  let g (v : (I × J) × I × J) := tensors Y H v.1 v.2 * N v.1 v.2
  have he : ∑ t, f t = ∑ v, g v := by
    apply Fintype.sum_equiv (arrange I J)
    rintro ⟨⟨i,k⟩,j,l⟩
    have hh : Y k i = Y i k := congrArg (fun A : Matrix I I ℝ => A i k) hy
    simp [f,g,tensors,arrange,hh]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f := g)] at he
  exact he

variable [DecidableEq I] [DecidableEq J] {a : Basis I} {b : Basis J}

def crossing (a : Basis I) (b : Basis J) (Y : Matrix I I ℝ) (H : Matrix J J ℝ) :
    Joint I J :=
  Matrix.of fun x y => ∑ z : I × J, Y y.1 z.1 * H x.2 z.2 * coupling a b z.1 z.2 x.1 y.2

theorem sum_interlace (a : Basis I) (b : Basis J) (Y : Matrix I I ℝ) (H : Matrix J J ℝ)
    (P : I × J → I × J → ℝ) :
    (∑ i : I × I, ∑ j : J × J, Y i.2 i.1 * H j.2 j.1 *
      ∑ k, ∑ l, coupling a b i.1 j.1 k l * P (k,j.2) (i.2,l)) =
    ∑ x, ∑ y, crossing a b Y H x y * P x y := by
  let g (v : (I × J) × (I × J) × (I × J)) :=
    Y v.2.1.1 v.2.2.1 * H v.1.2 v.2.2.2 *
    coupling a b v.2.2.1 v.2.2.2 v.1.1 v.2.1.2 * P v.1 v.2.1
  have he := (interlace I J).sum_comp g
  simp only [crossing,of_apply,Finset.mul_sum,Finset.sum_mul,← _root_.mul_assoc]
  simp only [Fintype.sum_prod_type] at he ⊢
  exact he

variable {u v : Series} {n : ℕ} {r : ℝ}
set_option maxHeartbeats 600000 in
theorem product_joint (ha : a.Stable) (hb : b.Stable) (hu : Stops n u) (hv : Stops n v)
    (hr : 1 < r) (Y : Matrix I I ℝ) (H : Matrix J J ℝ) (hy : Yᵀ = Y) :
    pair r ((leftOp r (a.col true) Y).act u) ((metric r (b.col false) H).act v) =
    ∑ x, ∑ y, (tensors Y H x y * normal n r (a.col true) (b.col false) u v x y +
      crossing a b Y H x y * patch n r (a.col true) (b.col false) u v x y) := by
  rw [product_pair hu hv hr (ha.margin true) (hb.margin false)]
  simp only [_root_.mul_add,Finset.sum_add_distrib,overlap_entry ha hb hu hv]
  rw [sum_arrange Y H hy,sum_interlace]

end
end Theory.KitaevCut.Renewal.Ends
