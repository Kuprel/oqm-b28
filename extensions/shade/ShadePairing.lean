import ShadeFields

/-!
# Coefficientwise domination and the sum over a free endpoint
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Shade
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Polynomial

def overlap (u v : Colors n) := ∑ x, u x * v x

theorem overlap_coeff (u v : Colors n) (j : ℕ) :
    ((overlap u v).coeff j : ℝ) =
      ∑ w ∈ HasAntidiagonal.antidiagonal j, atMark u w.1 ⬝ᵥ atMark v w.2 := by
  simp only [overlap,finsetSum_coeff,coeff_mul,Nat.cast_sum,Nat.cast_mul]
  rw [Finset.sum_comm]
  rfl

theorem le_straight (n k i : ℕ) :
    (crossed n k).coeff i ≤ (straight n k).coeff i := by
  suffices ((crossed n k).coeff i : ℝ) ≤ (straight n k).coeff i by exact_mod_cast this
  change ((overlap (half n k) (times (both n) (half n k))).coeff i : ℝ) ≤
    (overlap (half n k) (half n k)).coeff i
  rw [overlap_coeff,overlap_coeff]
  apply sum_le_sum
  intro w _
  rw [atMark_j]
  exact (part_cone n k w.1).2.compare (part_cone n k w.2).2

theorem all_steps (t : ℝ) (n k : ℕ) :
    put t (straight n k) = free n ⬝ᵥ vector t n (2*k) := by
  have hw : (walk n t)ᵀ = walk n t := by
    rw [split_walk,transpose_add,transpose_smul]
    exact congrArg₂ (· + ·) (symm_idle n) (congrArg (t • ·) (symm_paint n))
  have hh : (walk n t ^ k)ᵀ = walk n t ^ k := by rw [transpose_pow,hw]
  rw [put_straight,two_mul]
  unfold vector
  rw [pow_add,← mulVec_mulVec,symm_dot hh (free n)]
  rfl

theorem as_sum (n k : ℕ) : straight n k = ∑ x, half n (2*k) x := by
  have hf : Function.Injective (Nat.castRingHom ℝ) := RingHom.injective_nat _
  apply Polynomial.map_injective _ hf
  apply Polynomial.funext
  intro t
  rw [eval_map,eval_map]
  change put t (straight n k) = put t (∑ x, half n (2*k) x)
  rw [all_steps,← put_half,map_sum]
  simp [dotProduct,free]

theorem straight_coeff (n k i : ℕ) :
    ((straight n k).coeff i : ℝ) = free n ⬝ᵥ part n (2*k) i := by
  simp [as_sum,dotProduct,free,part,atMark]

end
end Theory.KitaevCut.Shade
