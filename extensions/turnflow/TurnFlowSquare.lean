import TurnFlowPair

/-!
# Bounding the part of the mixed expression that preserves the bit parity
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.TurnFlow
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {u y w : V n} {v : V (n+1)} {K c b : ℝ}


open Turn KinkSquare


theorem zero_anti (n : ℕ) :
    D 0 n * T n + T n * D 0 n = -((2:ℝ) • J n) := by
  cases n with
  | zero => simp [D,T,J]; module
  | succ n =>
    have e : P 0 1 (D 0 n) (T n) = P 0 0 (D 0 n) (T n) := by simp [P]
    let Q : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ := fromBlocks 0 1 1 0
    change P 0 1 (D 0 n) (T n) * Q + Q * P 0 1 (D 0 n) (T n) =
      -((2:ℝ) • fromBlocks 0 (T n) (T n) 0)
    unfold Q
    rw [e,P,fromBlocks_multiply,fromBlocks_multiply,fromBlocks_add,
      fromBlocks_smul,fromBlocks_neg]
    congr 1 <;> simp <;> module

theorem pin_square (x : V n) : pinned (pinned x) =
    free (free x) + (4:ℝ) • x - (4:ℝ) • (J n *ᵥ x) := by
  have h := congrArg (fun M => M *ᵥ x) (zero_anti n)
  simp only [add_mulVec,← mulVec_mulVec,neg_mulVec,smul_mulVec] at h
  have h' : T n *ᵥ T n *ᵥ x = x := by rw [mulVec_mulVec,(site zero_lt_one _).tsq,one_mulVec]
  simp only [pinned,free,mulVec_add,mulVec_smul,mulVec_neg,neg_neg,h']
  rw [show D 0 n *ᵥ T n *ᵥ x = -((2:ℝ) • (J n *ᵥ x)) - T n *ᵥ D 0 n *ᵥ x from
    eq_sub_of_add_eq h]
  module

theorem pointwise {x : V n} (hx : ∀ z, 0 ≤ x z) (z : Cube n) :
    free (free x) z ≤ (4*(n:ℝ)+1)*x z := by
  induction n with
  | zero => rw [free_zero,free_zero]; norm_num
  | succ n ih =>
    have left : ∀ z, 0 ≤ lo x z := fun _ => hx _
    have right : ∀ z, 0 ≤ hi x z := fun _ => hx _
    cases z with
    | inl z =>
      change lo (free (free x)) z ≤ _ * lo x z
      rw [free_left,free_left]
      push_cast
      linarith only [ih left z,left z]
    | inr z =>
      have h : 0 ≤ (J n *ᵥ hi x) z :=
        Finset.sum_nonneg fun i _ => mul_nonneg ((site zero_lt_one n).jpos z i) (right i)
      change hi (free (free x)) z ≤ _ * hi x z
      rw [free_right,free_right,pin_square,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
        smul_eq_mul,smul_eq_mul]
      push_cast
      linarith only [ih right z,h]

theorem even_bound (hu : ∀ z, 0 ≤ u z) (hy : ∀ z, 0 ≤ y z) :
    free (free u) ⬝ᵥ y ≤ (4*(n:ℝ)+1)*(u ⬝ᵥ y) := by
  unfold dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pointwise hu i) (hy i)

theorem resolve (hu : Good (D t n) u 0) :
    flux u = free (free u) - (2*t) • (T n *ᵥ (direction n *ᵥ u)) := by
  have h : D 0 n *ᵥ u = -(t • (direction n *ᵥ u)) :=
    neg_eq_iff_eq_neg.mp (free_root hu)
  unfold flux reversePin free
  simp only [h,mulVec_neg,neg_neg,mulVec_smul,smul_neg,smul_smul,sub_eq_add_neg]

theorem upper (hu : Good (D t n) u 0) (hy : ∀ z, 0 ≤ y z) :
    flux u ⬝ᵥ y ≤ (4*(n:ℝ)+1)*(u ⬝ᵥ y) -
       2*t * ((T n *ᵥ (direction n *ᵥ u)) ⬝ᵥ y) := by
  rw [resolve hu,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  exact sub_le_sub (even_bound hu.nonneg hy) le_rfl

end
end Theory.KitaevCut.TurnFlow
