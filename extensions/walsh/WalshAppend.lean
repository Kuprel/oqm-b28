import WalshLift

/-!
# How the signed charge acts on the two extensions
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Walsh
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem D_flat (x : Vec n) (t : ℝ) :
    D t (n+1) *ᵥ flat x = flat (D t n *ᵥ x) + t • twist x := by
  induction n with
  | zero => apply halves_eq <;> simp; module
  | succ n ih =>
    apply halves_eq
    · simp only [keep_D,keep_flat,add_flat,ih,keep_add,keep_scale,keep_twist,
        flat_add,flat_scale]
      module
    · simp only [add_D,keep_flat,add_flat,ih,T_flat,add_add,add_scale,add_twist,
        flat_sub,flat_scale]
      module

theorem D_twist (x : Vec n) (t : ℝ) :
    D t (n+1) *ᵥ twist x = t • flat x - twist (D t n *ᵥ x) -
       (2:ℝ) • twist (L n *ᵥ x) := by
  induction n with
  | zero => apply halves_eq <;> simp; module
  | succ n ih =>
    apply halves_eq
    · simp only [keep_D,keep_twist,add_twist,ih,keep_sub,keep_scale,keep_flat,
        keep_L,twist_add,twist_scale]
      module
    · have neg : ∀ x : Vec n, twist (-x) = -twist x := by
        intro y;rw [twist, ← neg_one_smul ℝ y]
        change L (n+1) *ᵥ flat ((-1:ℝ) • y) = _
        rw [flat_scale,mulVec_smul,neg_one_smul,twist]
      simp only [add_D,keep_twist,add_twist,mulVec_neg,ih,T_twist,add_sub,add_scale,add_flat,
        add_L,twist_sub,twist_scale,neg]
      module

theorem flat_dot (x y : Vec n) : flat x ⬝ᵥ flat y = 2*(x ⬝ᵥ y) := by
  induction n with
  | zero => rw [pair_dot];exact (two_mul _).symm
  | succ n ih =>
    rw [pair_dot,keep_flat,add_flat,keep_flat,add_flat,ih,ih,pair_dot x,mul_add]

theorem twist_dot (x y : Vec n) : twist x ⬝ᵥ twist y = 2*(x ⬝ᵥ y) := by
  induction n with
  | zero => simp only [pair_dot,twist_z,keep_pair,add_pair,neg_dotProduct,dotProduct_neg,neg_neg,
      two_mul]
  | succ n ih =>
    rw [pair_dot,keep_twist,add_twist,keep_twist,add_twist,neg_dotProduct,dotProduct_neg,
      neg_neg,ih,ih,pair_dot x,mul_add]

theorem cross_dot (x y : Vec n) : flat x ⬝ᵥ twist y = 0 := by
  induction n with
  | zero => rw [pair_dot,flat_z,twist_z,keep_pair,add_pair,keep_pair,add_pair,
      dotProduct_neg,add_neg_cancel]
  | succ n ih =>
    rw [pair_dot,keep_flat,add_flat,keep_twist,add_twist,dotProduct_neg,ih,ih,neg_zero,add_zero]

end
end Theory.KitaevCut.Walsh
