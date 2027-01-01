import SourcePolySource

/-!
# The vector recurrence and its scalar polynomial
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.SourcePoly
open Finset Matrix KitaevLimit Set
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ : ℝ} {l : ℕ}

open Theory.KitaevCut.Localization
variable {f g : Column n} {V W : ℕ → Column n} {A B : ℕ → ℝ}

def poly (m : ℕ) (A : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ range (m+1), t^i * A i

def curve (m : ℕ) (V : ℕ → Column n) (t : ℝ) : Column n :=
  ∑ i ∈ range m, t^i • V i

def total (V : ℕ → Column n) (i : ℕ) : ℝ :=
  ∑ x, V i x

/-- The unknowns are columns V i, with no condition on their signs.
The recurrence can be solved downwards using the square of direction. -/
structure Witness (m : ℕ) (f : Column n) (V : ℕ → Column n) (A : ℕ → ℝ) : Prop where
  source : Admissible f
  top : V m = 0
  low : D 0 n *ᵥ V 0 = A 0 • f
  row : ∀ j < m, D 0 n *ᵥ V (j+1) + direction n *ᵥ V j = A (j+1) • f

theorem backward (j : ℕ) :
    D 0 n *ᵥ V (j+1) + direction n *ᵥ V j = A (j+1) • f ↔
    ((n:ℝ)+1) • V j = direction n *ᵥ (A (j+1) • f - D 0 n *ᵥ V (j+1)) := by
  have e (v : Column n) : direction n *ᵥ (direction n *ᵥ v) = ((n:ℝ)+1) • v := by
    rw [mulVec_mulVec,direction_sq,smul_mulVec,one_mulVec]
  rw [add_comm,← eq_sub_iff_add_eq,← e]
  have h : Function.Injective (direction n).mulVec := by
    intro v w hw
    have q := congrArg (direction n).mulVec hw
    rw [e,e] at q
    exact smul_right_injective _ (by positivity : ((n:ℝ)+1) ≠ 0) q
  exact h.eq_iff.symm

theorem Witness.evaluate (h : Witness m f V A) (t : ℝ) :
    D t n *ᵥ curve m V t = poly m A t • f := by
  have first : D 0 n *ᵥ curve m V t =
      ∑ i ∈ range (m+1), t^i • (D 0 n *ᵥ V i) := by
    simp only [curve,mulVec_sum,mulVec_smul,sum_range_succ,h.top,mulVec_zero,
      smul_zero,add_zero]
  rw [affine t 0,sub_zero,add_mulVec,first,sum_range_succ',pow_zero,one_smul,h.low,
    add_right_comm,poly,sum_range_succ',pow_zero,one_mul,add_smul]
  simp only [smul_mulVec,curve,mulVec_sum,mulVec_smul,sum_smul]
  rw [← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [smul_smul,← pow_succ,← smul_add,h.row j (mem_range.mp hj),smul_smul]

theorem Witness.mass (h : Witness m f V A) (t : ℝ) :
    (∑ x, curve m V t x) = poly m (total V) t := by
  simp only [curve,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,poly,total,sum_range_succ,
    h.top,Pi.zero_apply,sum_const_zero,mul_zero,add_zero]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem Witness.vanishes (h : Witness m f V A) (ht : 0 < t)
    (hz : (D t n).det = 0) : poly m A t = 0 :=
  h.source.detect ht (h.evaluate t) hz

theorem Witness.zero_iff (h : Witness m f V A) (ht : 0 < t)
    (hb : poly m (total V) t ≠ 0) :
    (D t n).det = 0 ↔ poly m A t = 0 := by
  refine h.source.detect_iff ht (h.evaluate t) fun h0 => hb ?_
  rw [← h.mass,h0]
  simp

end
end Theory.KitaevCut.SourcePoly
