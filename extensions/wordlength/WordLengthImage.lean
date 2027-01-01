import WordLengthSums

/-! The transformed local terms also preserve the nonnegative cone. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WordLength
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open AnchorPower

open PowerWords
variable {a₁ a₂ : ℝ} {p₁ p₂ : Cube n}

def code (i : ℕ) (z : Cube n) := spin n (i+1) z * spin n i z

theorem code_pm (i : ℕ) (z : Cube n) : code i z = 1 ∨ code i z = -1 := by
  rcases spin_pm i z with h|h <;> rcases spin_pm (i+1) z with g|g <;> norm_num [code,h,g]

theorem F_pair (i : ℕ) (x : V n) (z : Cube n) :
    F (swapPair i x) z = code i z * F x z := by
  rw [swapPair,FX,FX]
  simp only [Z,code,mul_assoc]

theorem F_bonus (i : ℕ) (x : V n) (z : Cube n) :
    F (bonus i x) z = (1 + code i z) * F x z + F x (toggle n i z) := by
  rw [bonus_eq]
  have e (a b : V n) : F (a+b) = F a + F b := by rw [F,F,F,mulVec_add]
  rw [e,e,FZ,Pi.add_apply,Pi.add_apply,F_pair]
  unfold X
  ring

theorem F_gate (i : ℕ) (x : V n) (z : Cube n) :
    F (gate i x) z =
      if code (i+1) z = 1 then F x z else F x (toggle n i z) := by
  have e : F (gate i x) = (1/2:ℝ) •
      (F x + F (Z i x) + (F (swapPair (i+1) x) - F (Z i (swapPair (i+1) x)))) := by
    rw [gate_eq]
    simp only [F,mulVec_smul,mulVec_add,mulVec_sub]
  have h : code (i+1) (toggle n i z) = code (i+1) z := by
    rw [code,code,same_bit (by omega : i+1+1 ≠ i),same_bit (by omega : i+1 ≠ i)]
  rw [e,FZ,FZ]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,X,F_pair,h]
  rcases code_pm (i+1) z with p|p <;> norm_num [p] <;> ring

theorem F_idle (x : V n) (z : Cube n) :
    F (idle n *ᵥ x) z = F x z + 4 * ∑ i ∈ Finset.range n, F (gate i x) z := by
  rw [idle_sum]
  simp only [F,mulVec_add,mulVec_smul,Matrix.mulVec_sum,Pi.add_apply,Pi.smul_apply,
    Finset.sum_apply,smul_eq_mul]

theorem F_move (x : V n) (z : Cube n) :
    F (move n *ᵥ x) z = ∑ i ∈ Finset.range n, F (bonus i x) z := by
  rw [move_sum]
  simp only [F,Matrix.mulVec_sum,Finset.sum_apply]

end
end Theory.KitaevCut.WordLength
