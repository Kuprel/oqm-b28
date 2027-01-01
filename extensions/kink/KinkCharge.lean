import KinkTail

/-!
# The first occupied bit splits the zero-field charge
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.Kink
open Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

def base {n : ℕ} (x y : V n) : ℝ := -(x ⬝ᵥ (D 0 n *ᵥ y))

def edge {n : ℕ} (x y : V n) : ℝ := x ⬝ᵥ (T n *ᵥ y)

def pin {n : ℕ} (x y : V n) : ℝ := 2 * edge x y - base x y

theorem base_zero (x y : V 0) : base x y = x () * y () := by
  rw [base,D,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul,scalar]
  ring

theorem edge_zero (x y : V 0) : edge x y = x () * y () := by
  simp [edge,T,scalar]

theorem pin_zero (x y : V 0) : pin x y = x () * y () := by
  rw [pin,edge_zero,base_zero]
  ring

theorem base_more (x y : V (n+1)) :
    base x y = base (x ∘ Sum.inl) (y ∘ Sum.inl) + pin (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  change Cube n ⊕ Cube n → ℝ at x y
  change -(x ⬝ᵥ (P 0 1 (D 0 n) (T n) *ᵥ y)) = _
  rw [P,fromBlocks_mulVec,dot_sum x]
  simp only [pin,base,edge,Sum.elim_comp_inl,Sum.elim_comp_inr,zero_mulVec,zero_add,add_zero,
    mul_zero,zero_smul,smul_mulVec,sub_mulVec,neg_mulVec,dotProduct_sub,dotProduct_neg,
    dotProduct_smul,smul_eq_mul]
  ring!

theorem edge_more (x y : V (n+1)) :
    edge x y = (x ∘ Sum.inl) ⬝ᵥ (y ∘ Sum.inr) + (x ∘ Sum.inr) ⬝ᵥ (y ∘ Sum.inl) := by
  change Cube n ⊕ Cube n → ℝ at x y
  change x ⬝ᵥ ((fromBlocks 0 1 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) *ᵥ y) = _
  rw [fromBlocks_mulVec,dot_sum x]
  simp only [Sum.elim_comp_inl,Sum.elim_comp_inr,zero_mulVec,zero_add,add_zero,one_mulVec]
  rfl

theorem edge_symm (x y : V n) : edge x y = edge y x := by
  rw [edge,edge,symm_dot (site zero_lt_one n).tsym,dotProduct_comm]

theorem base_symm (x y : V n) : base x y = base y x := by
  induction n with
  | zero => rw [base_zero,base_zero,mul_comm]
  | succ n ih =>
    rw [base_more,base_more,pin,pin,edge_symm (x ∘ Sum.inr),ih (x ∘ Sum.inl),ih (x ∘ Sum.inr)]

theorem pin_symm (x y : V n) : pin x y = pin y x := by
  rw [pin,pin,edge_symm,base_symm]

end
end Theory.KitaevCut.Kink
