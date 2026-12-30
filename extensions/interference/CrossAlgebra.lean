import ClosureBound

/-!
# The off-diagonal term in the joint trial

Two anticommuting trial directions contribute a term that can be
rewritten as an anticommutator plus products of boundary observables.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevBlock.Interference
open Closure Surface KitaevPauli Set
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}


variable {Q a b X Y A B : Register n}

def crossTerm (Q a b : Register n) :=
  -(b * (Q*Q) * a) - a * (Q*Q) * b

def witness (a b X Y : Register n) := (1 + X)*b + (1 + Y)*a

theorem mixed_cost (hab : a*b = -(b*a)) (ha : a*a = 1) (hB : B*B = 1)
    (h₁ : A*B = a*b) (h₂ : B*A = b*a)
    (hH : B*(Q*Q)*B = a*(Q*Q)*a) :
    A*(Q*Q)*B + B*(Q*Q)*A = crossTerm Q a b := by
  calc
    _ = A*B*(B*(Q*Q)*B) + B*(Q*Q)*B*(B*A) := by
      have rem (Z : Register n) : B*(B*Z) = Z := by rw [← mul_assoc,hB,one_mul]
      simp only [mul_assoc,rem]
    _ = _ := by
      have red (Z : Register n) : a*(b*(a*Z)) = -(b*Z) := by
        rw [← mul_assoc,hab,neg_mul,mul_assoc b,← mul_assoc a a,ha,one_mul]
      have rem : a*(b*a) = -b := by rw [← mul_assoc,hab,neg_mul,mul_assoc,ha,mul_one]
      rw [h₁,h₂,hH]
      unfold crossTerm
      simp only [mul_assoc,red,rem,mul_neg,sub_eq_add_neg]

theorem commutator (hq : bracket Q a = (2*(1-α)) • 1 + (2*α) • X) :
    (2*α) • (Q*(1+X) - (1+X)*Q) = Q*Q*a - a*(Q*Q) := by
  calc
    _ = Q * bracket Q a - bracket Q a * Q := by
      rw [hq]
      simp only [mul_add,add_mul,one_mul,mul_one,smul_mul_assoc,mul_smul_comm]
      module
    _ = _ := by unfold bracket; noncomm_ring

theorem one_term (hq : bracket Q a = (2*(1-α)) • 1 + (2*α) • X) (b : Register n) :
    (2*α) • bracket Q ((1+X)*b) =
      (Q*Q*a-a*(Q*Q))*b + (2*α) • ((1+X)*bracket Q b) := by
  rw [← commutator hq,smul_mul_assoc,← smul_add]
  unfold bracket
  congr 1
  noncomm_ring

theorem cross_identity (hab : a*b = -(b*a)) (hxy : Y*X = X*Y)
    (ha : bracket Q a = (2*(1-α)) • 1 + (2*α) • X)
    (hb : bracket Q b = (2*(1-α)) • 1 + (2*α) • Y) :
    (2*α) • bracket Q (witness a b X Y) =
      crossTerm Q a b + (4*α*(1-α)) • (1+1+X+Y) + (4*α^2) • (X+Y+(2:ℝ) • (X*Y)) := by
  rw [witness,bracket_swap,bracket_add,bracket_swap _ Q,bracket_swap _ Q,smul_add,
    one_term ha,one_term hb,ha,hb,crossTerm]
  simp only [sub_mul,add_mul,mul_add,mul_smul_comm,one_mul,mul_one,hxy,
    mul_assoc (Q*Q) a b,mul_assoc (Q*Q) b a,hab,mul_neg]
  module

end
end Theory.KitaevBlock.Interference
