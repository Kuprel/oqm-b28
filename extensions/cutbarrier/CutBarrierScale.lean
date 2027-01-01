import CutBarrierUniform

/-!
# Clearing the denominator in the signed charge
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.Barrier
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization
noncomputable section
variable {n : ℕ} {a b c d e s t k r : ℝ} {u v w z y : Cube n → ℝ}

variable {M m p h L : ℝ}

def scaled (p L : ℝ) (w : Cube n → ℝ) : Cube n → ℝ :=
  p • (direction n *ᵥ w) + L • (D 0 n *ᵥ w)

theorem scaled_eq (hL : 0 < L) (p : ℝ) (w : Cube n → ℝ) :
    scaled p L w = L • (D (p/L) n *ᵥ w) := by
  rw [scaled,affine (p/L) 0,sub_zero,add_mulVec,smul_mulVec,smul_add,
    smul_smul,mul_div_cancel₀ _ hL.ne',add_comm]

theorem scaled_sq (hL : 0 < L) (p : ℝ) (w : Cube n → ℝ) (i : Cube n) :
    scaled p L (scaled p L w) i = L^2 * sqAt (p/L) w i := by
  rw [scaled_eq hL,scaled_eq hL,mulVec_smul,smul_smul,mulVec_mulVec,
    Pi.smul_apply,smul_eq_mul,← sq,sqAt]

structure Check (p h L M m : ℝ) (w y z : Cube n → ℝ) : Prop where
  denominator : 0 < L
  numerator : 0 < h
  low : h ≤ p
  high : p+h ≤ L
  margin : 0 < m
  cap : m ≤ M
  anchor : 0 < w (vac n)
  fixed : z (vac n) = 0
  box : ∀ i, 0 ≤ z i ∧ z i ≤ w i ∧ w i ≤ M
  room : ∀ i, (n+1:ℝ)*z i < m
  slope0 : ∀ i, m ≤ slope 0 w y i
  slope1 : ∀ i, m ≤ slope 1 w y i
  error : ∀ i, |scaled p L w i| < h*m
  gap : ∀ i, i ≠ vac n → 18*(n+1:ℝ)^2*h*L*M < scaled p L (scaled p L z) i

theorem Check.uniform (hc : Check p h L M m w y z) :
    Uniform (p/L) (h/L) M m w y z := by
  have hL := hc.denominator
  refine ⟨div_pos hc.numerator hL,div_le_div_of_nonneg_right hc.low hL.le,?_,hc.margin,hc.cap,
    hc.anchor,hc.fixed,hc.box,hc.room,hc.slope0,hc.slope1,?_,?_⟩
  · rw [← add_div,div_le_iff₀ hL,one_mul]
    exact hc.high
  · intro i
    have e := hc.error i
    rw [scaled_eq hL,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hL] at e
    rw [div_mul_eq_mul_div,lt_div_iff₀ hL,mul_comm]
    exact e
  · intro i hi
    have e := hc.gap i hi
    rw [scaled_sq hL] at e
    apply lt_of_mul_lt_mul_left _ (sq_nonneg L)
    rw [← mul_assoc,← mul_assoc,← mul_assoc]
    convert e using 1
    field_simp

theorem Check.result (hc : Check p h L M m w y z) :
    (∃! t : ℝ, 0 < t ∧ (D t n).det = 0) ∧
    (∀ t : ℝ, 0 < t → (D t n).det = 0 → |t-p/L| < h/L) ∧
    (∀ t : ℝ, 0 < t → (D t n).det = 0 → ∀ u, Good (D t n) u 0 →
      0 < u ⬝ᵥ (direction n *ᵥ u)) := by
  have x := hc.uniform.test
  exact ⟨x.unique,fun _ ht hr => x.window.contains ht hr,
    fun _ ht hr _ hu => x.cross ht hr hu ht hr hu⟩

end
end Theory.KitaevCut.Barrier
