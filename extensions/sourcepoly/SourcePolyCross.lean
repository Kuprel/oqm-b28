import SourcePolyRatio

/-!
# Using two different sources without sign requirements on their solutions
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.SourcePoly
open Finset Matrix KitaevLimit Set
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ : ℝ} {l : ℕ}

open Theory.KitaevCut.Localization
variable {f g : Column n} {V W : ℕ → Column n} {A B : ℕ → ℝ}

def PositivePairs (l m : ℕ) (V W : ℕ → Column n) : Prop :=
  (∀ i < l, ∀ j < m, 0 ≤ V i ⬝ᵥ (direction n *ᵥ W j)) ∧
  ∃ i < l, ∃ j < m, 0 < V i ⬝ᵥ (direction n *ᵥ W j)

theorem curves_pair (l m : ℕ) (V W : ℕ → Column n) (a b : ℝ) :
    curve l V a ⬝ᵥ (direction n *ᵥ curve m W b) =
    ∑ i ∈ range l, ∑ j ∈ range m, a^i * b^j * (V i ⬝ᵥ (direction n *ᵥ W j)) := by
  simp only [curve,mulVec_sum,sum_dotProduct,dotProduct_sum,
    mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem PositivePairs.value (h : PositivePairs l m V W) (ha : 0 < a) (hb : 0 < b) :
    0 < curve l V a ⬝ᵥ (direction n *ᵥ curve m W b) := by
  rw [curves_pair]
  obtain ⟨hn,i,hi,j,hj,hp⟩ := h
  refine sum_pos' (fun i hi => sum_nonneg fun j hj =>
    mul_nonneg (by positivity) (hn i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)))
    ⟨i,Finset.mem_range.mpr hi,sum_pos' (fun k hk => ?_) ⟨j,Finset.mem_range.mpr hj,?_⟩⟩
  · exact mul_nonneg (by positivity) (hn i hi k (Finset.mem_range.mp hk))
  exact mul_pos (by positivity) hp

theorem PositivePairs.equal (h : PositivePairs l m V W)
    (hV : Witness l f V A) (hW : Witness m g W B)
    (ha : 0 < a) (hb : 0 < b) (hx : (D a n).det = 0) (hy : (D b n).det = 0) : a = b :=
  cross_root hV.source hW.source ha hb (hV.evaluate a) (hW.evaluate b) hx hy
    (h.value ha hb).ne'

/-- The mixed pairing can also be computed with just two scalar
readouts at each parameter. -/
theorem difference (hV : Witness l f V A) (hW : Witness m g W B)
    (ha : 0 < a) (b : ℝ) :
    (a-b) * (curve l V a ⬝ᵥ (direction n *ᵥ curve m W b)) =
      poly l A a * (f ⬝ᵥ curve m W b) - poly m B b * (curve l V a ⬝ᵥ g) := by
  have e := symm_dot (site ha n).dsym (curve l V a) (curve m W b)
  rw [hV.evaluate,affine a b,add_mulVec,hW.evaluate,smul_mulVec,dotProduct_add,
    dotProduct_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,smul_eq_mul] at e
  linarith only [e]

end
end Theory.KitaevCut.SourcePoly
