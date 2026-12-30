import ProductMatrices

/-!
# Coefficients of an iterated affine matrix
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products
open _root_.Theory.KitaevCut.Localization Filter Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}

def row (n m : ℕ) : ℕ → Vec n :=
  Nat.rec (motive := fun _ => ℕ → Vec n)
    (fun i => if i = 0 then Pi.single (vac n) 1 else 0)
    (fun _ f i => left n *ᵥ f i + if i = 0 then 0 else right n *ᵥ f (i-1)) m

theorem row_zero (n i : ℕ) : row n 0 i =
    if i = 0 then Pi.single (vac n) 1 else 0 := rfl

theorem row_next (n m i : ℕ) : row n (m+1) i =
    left n *ᵥ row n m i + if i = 0 then 0 else right n *ᵥ row n m (i-1) := rfl

theorem row_gt (n : ℕ) (h : m < i) : row n m i = 0 := by
  induction m generalizing i with
  | zero => rw [row_zero,ite_eq_right (by omega)]
  | succ m ih =>
    rw [row_next,ite_eq_right (by omega),ih (by omega),ih (by omega),mulVec_zero,mulVec_zero,add_zero]

def up (v : Vec n) : Cube n → ℝ := coe ∘ v

theorem up_vec (M : IMat n) (v : Vec n) :
    up (M *ᵥ v) = coe.mapMatrix M *ᵥ up v := funext (coe.map_mulVec M v)

theorem up_add (v w : Vec n) : up (v + w) = up v + up w := by
  ext x
  simp [up]

theorem up_zero (n : ℕ) : up (0 : Vec n) = 0 := by
  ext x
  simp [up]

theorem next_column (t : ℝ) (n m : ℕ) :
    column t n (m+1) = step t n *ᵥ column t n m := by
  rw [column,column,pow_succ',mulVec_mulVec]

theorem expand (t : ℝ) (n m : ℕ) :
    column t n m = ∑ i ∈ Finset.range (m+1), t^i • up (row n m i) := by
  induction m with
  | zero =>
    simp only [column,pow_zero,one_mulVec,row_zero]
    ext x
    simp [up,Pi.single_apply,coe]
  | succ m ih =>
    rw [next_column,ih,lift_step,add_mulVec,smul_mulVec,mulVec_sum,mulVec_sum,
      Finset.smul_sum]
    simp only [row_next,up_add,smul_add,Finset.sum_add_distrib,mulVec_smul]
    congr 1
    · conv => rhs; rw [Finset.sum_range_succ]
      rw [row_gt n (Nat.lt_succ_self m),mulVec_zero,up_zero,smul_zero,add_zero]
      simp only [up_vec]
    · conv => rhs; rw [Finset.sum_range_succ']
      simp only [ite_true,up_zero,smul_zero,add_zero,Nat.succ_ne_zero,ite_false,
        Nat.add_sub_cancel,up_vec,smul_smul,pow_succ']

end
end Theory.KitaevCut.Products
