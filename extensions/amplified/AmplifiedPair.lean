import AmplifiedMass

/-!
# A length-independent bound for the rescaled pairing

Use both right-hand sides of the modified linear system. Their
pairing can be estimated without bounding the signed ground energy.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Amplified
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Susceptibility
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def weight (t a : ℝ) (n : ℕ) := (stronger t a n)⁻¹ *ᵥ u t n
def wave (t a : ℝ) (n : ℕ) := (stronger t a n)⁻¹ *ᵥ ((2+a/2) • source t n)

theorem weight_eq (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 < 1+2*t-a) (n : ℕ) : stronger t a n *ᵥ weight t a n = u t n :=
  solve (stronger_low ht ha n) hb _

theorem wave_eq (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 < 1+2*t-a) (n : ℕ) :
    stronger t a n *ᵥ wave t a n = (2+a/2) • source t n :=
  solve (stronger_low ht ha n) hb _

theorem weight_pos (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 < 1+2*t-a) (n : ℕ) : 0 ≤ weight t a n :=
  solve_pos (stronger_low ht ha n) hb (stronger_neg ht ha n) (u_pos ht n)

theorem wave_pos (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 < 1+2*t-a) (n : ℕ) : 0 ≤ wave t a n :=
  solve_pos (stronger_low ht ha n) hb (stronger_neg ht ha n)
    (smul_nonneg (by positivity) (source_pos ht n))

theorem weight_le (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 < 1+2*t-a) (n : ℕ) :
    (1+2*t-a) * (u t n ⬝ᵥ weight t a n) ≤ 1 := by
  have h := solve_bound (stronger_low ht ha n) hb (u t n)
  rw [(ground ht n).unit] at h
  have e := unit_dot (by norm_num : (0:ℝ) < 1) (ground ht n).unit
    (f := (1+2*t-a) • weight t a n) (by
      rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,one_pow,← mul_assoc,← sq]
      exact h)
  rwa [dotProduct_smul,smul_eq_mul] at e

theorem wave_charge (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 < 1+2*t-a) (n : ℕ) :
    modified t a n *ᵥ wave t a n + value t n • wave t a n =
      u t n + (offset t a) • weight t a n := by
  have e : stronger t a n * modified t a n = modified t a n * stronger t a n := by
    rw [stronger_eq ht,sub_mul,mul_sub,Matrix.mul_assoc,smul_mul_assoc,mul_smul_comm,
      one_mul,mul_one]
  apply mulVec_injective_iff_isUnit.mpr ((stronger t a n).isUnit_iff_isUnit_det.mpr
    (invertible (stronger_low ht ha n) hb))
  rw [mulVec_add,mulVec_mulVec,e,← mulVec_mulVec,mulVec_smul,wave_eq ht ha hb,
    mulVec_add,mulVec_smul,mulVec_smul,weight_eq ht ha hb,stronger_eq ht,sub_mulVec,← mulVec_mulVec,
    modified_ground ht,smul_mulVec,one_mulVec]
  simp only [mulVec_add,mulVec_smul,modified_ground ht]
  module

theorem pairing (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 < 1+2*t-a) (n : ℕ) :
    2*(2+a/2)*value t n * (source t n ⬝ᵥ weight t a n) +
      (2+a/2) * (source t n ⬝ᵥ wave t a n) =
      1 + offset t a * (u t n ⬝ᵥ weight t a n) := by
  have h := symm_dot (stronger_tr (a := a) ht n) (wave t a n) (weight t a n)
  rw [weight_eq ht ha hb,wave_eq ht ha hb,smul_dotProduct,smul_eq_mul,
    dotProduct_comm (wave t a n)] at h
  have e := congrArg (fun f => u t n ⬝ᵥ f) (wave_charge ht ha hb n)
  simp only [dotProduct_add,symm_dot (modified_tr ht n),modified_ground ht,
    add_dotProduct,smul_dotProduct,dotProduct_smul,(ground ht n).unit,smul_eq_mul,h] at e
  linarith only [e]

def cap (t a : ℝ) := 2*(1 + offset t a / (1+2*t-a)) / (2+a/2)

theorem cap_pos (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 < 1+2*t-a) :
    0 < cap t a := by unfold cap offset; positivity

theorem rescaled_bound (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 < 1+2*t-a) (n : ℕ) :
    4*value t n * (source t n ⬝ᵥ weight t a n) ≤ cap t a := by
  have e := dotProduct_nonneg_of_nonneg (source_pos ht n) (wave_pos ht ha hb n)
  have d : 0 ≤ offset t a := by unfold offset; positivity
  have b : offset t a * (u t n ⬝ᵥ weight t a n) ≤ offset t a / (1+2*t-a) := by
    apply (le_div_iff₀ hb).mpr
    linarith only [mul_le_mul_of_nonneg_left (weight_le ht ha hb n) d]
  apply (le_div_iff₀ (show 0 < 2+a/2 by positivity)).mpr
  linarith only [pairing ht ha hb n, mul_nonneg (by positivity : 0 ≤ 2+a/2) e,b]

end
end Theory.KitaevCut.Amplified
