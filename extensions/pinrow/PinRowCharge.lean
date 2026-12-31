import PinRowWalk

/-!
# Removing the scalar part of the square of the charge
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PinRow
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem scalar_identity (ht : 0 < t) (n : ℕ) :
    D t n * D t n + layer n t = level n t • (1 : Mat n) := by
  induction n with
  | zero =>
    rw [D,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul]
    ext x y
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,layer_apply,ordinary,marked,
      Matrix.zero_apply,Nat.cast_zero,level]
    ring
  | succ n ih =>
    have h := P_sq (site ht n) 1
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,layer_apply]
    change (P t 1 (D t n) (T n) * P t 1 (D t n) (T n)) i j +
      ((ordinary (n+1) i j : ℝ) + t * marked (n+1) i j) =
      level (n+1) t * (1 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) i j
    rw [h,ordinary,marked]
    cases i with
    | inl x =>
      cases j with
      | inl y =>
        have he := congrFun (congrFun ih x) y
        simp only [fromBlocks_apply₁₁,Matrix.add_apply,Matrix.smul_apply]
        by_cases hxy : x = y <;> simp [-nsmul_eq_mul,Matrix.smul_apply,Matrix.one_apply,level,layer_apply,hxy]
          at he ⊢ <;> linarith only [he]
      | inr y => simp [-nsmul_eq_mul,Matrix.smul_apply,first_eq];ring
    | inr x =>
      cases j with
      | inl y => simp [-nsmul_eq_mul,Matrix.smul_apply,first_eq];ring
      | inr y =>
        have he := congrFun (congrFun ih x) y
        by_cases hxy : x = y <;> simp [-nsmul_eq_mul,Matrix.smul_apply,Matrix.one_apply,level,layer_apply,both_eq,hxy]
          at he ⊢ <;> linarith only [he]

theorem layer_symm (ht : 0 < t) (n : ℕ) : (layer n t)ᵀ = layer n t := by
  have e := eq_sub_of_add_eq' (scalar_identity ht n)
  rw [e,transpose_sub,transpose_mul,(site ht n).dsym,transpose_smul,transpose_one]

theorem level_zero (t : ℝ) : level 0 t = (t-1)^2 := by simp [level]; ring

theorem level_nonneg (ht : 0 < t) (n : ℕ) : 0 ≤ level n t := by
  have he : level n t = (t-1)^2 + (n:ℝ)*(2+t)^2 := by unfold level;ring
  rw [he]
  positivity

theorem root_layer {u : Vec n} (ht : 0 < t) (hu : Good (D t n) u 0) :
    layer n t *ᵥ u = level n t • u := by
  rw [eq_sub_of_add_eq' (scalar_identity ht n),sub_mulVec,smul_mulVec,one_mulVec,
    ← mulVec_mulVec,kernel hu,mulVec_zero,sub_zero]

end
end Theory.KitaevCut.PinRow
