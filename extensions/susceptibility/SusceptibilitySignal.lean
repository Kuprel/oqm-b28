import SusceptibilityMatrix

/-!
# A response computed by a single linear solve

All formulas here are identities on finite chains. The two solves
use the same mass matrix and either one gives the scalar response.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Susceptibility
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def source (t : ℝ) (n : ℕ) := T (n+1) *ᵥ u t n

def potential (t : ℝ) (n : ℕ) := (mass t n)⁻¹ *ᵥ u t n

def response (t : ℝ) (n : ℕ) := (mass t n)⁻¹ *ᵥ ((2:ℝ) • source t n)

def loss (t : ℝ) (n : ℕ) := 1 - 2 * (source t n ⬝ᵥ response t n)

theorem source_pos (ht : 0 < t) (n : ℕ) : 0 ≤ source t n :=
  fun x => Finset.sum_nonneg fun y _ => mul_nonneg ((endpoint ht n).tpos x y) (u_pos ht n y)

theorem source_unit (ht : 0 < t) (n : ℕ) : source t n ⬝ᵥ source t n = 1 := by
  rw [source,unit_image (endpoint ht n).tsym (endpoint ht n).tsq,(ground ht n).unit]

theorem source_pair (ht : 0 < t) (n : ℕ) :
    value t n * (source t n ⬝ᵥ u t n) = deficit t t n := by
  rw [dotProduct_comm,deficit_eq ht ht.le]; rfl

theorem potential_eq (ht : 0 < t) (n : ℕ) : mass t n *ᵥ potential t n = u t n :=
  solve (mass_low ht n) (by positivity) _

theorem response_eq (ht : 0 < t) (n : ℕ) :
    mass t n *ᵥ response t n = (2:ℝ) • source t n :=
  solve (mass_low ht n) (by positivity) _

theorem potential_pos (ht : 0 < t) (n : ℕ) : 0 ≤ potential t n :=
  solve_pos (mass_low ht n) (by positivity) (mass_neg ht n) (u_pos ht n)

theorem response_pos (ht : 0 < t) (n : ℕ) : 0 ≤ response t n :=
  solve_pos (mass_low ht n) (by positivity) (mass_neg ht n)
    (smul_nonneg (by norm_num) (source_pos ht n))

theorem potential_bound (ht : 0 < t) (n : ℕ) :
    (4*t)^2 * (potential t n ⬝ᵥ potential t n) ≤ 1 :=
  (solve_bound (mass_low ht n) (by positivity) _).trans_eq (ground ht n).unit

theorem response_bound (ht : 0 < t) (n : ℕ) :
    (2*t)^2 * (response t n ⬝ᵥ response t n) ≤ 1 := by
  have h := solve_bound (mass_low ht n) (by positivity) ((2:ℝ) • source t n)
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,source_unit ht] at h
  unfold response
  linarith only [h]

theorem reversed_ground (ht : 0 < t) (n : ℕ) :
    reversed t n *ᵥ u t n = value t n • u t n + (2:ℝ) • source t n := by
  rw [reversed,add_mulVec,(ground ht n).eig,smul_mulVec]; rfl

theorem reverse_response (ht : 0 < t) (n : ℕ) :
    reversed t n *ᵥ response t n + value t n • response t n = u t n := by
  have e : mass t n * reversed t n = reversed t n * mass t n := by
    rw [mass_eq ht,sub_mul,mul_sub,Matrix.mul_assoc,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  apply mulVec_injective_iff_isUnit.mpr ((mass t n).isUnit_iff_isUnit_det.mpr
    (invertible (mass_low ht n) (by positivity)))
  rw [mulVec_add,mulVec_mulVec,e,← mulVec_mulVec,mulVec_smul,response_eq ht,
    mass_eq ht,sub_mulVec,← mulVec_mulVec,reversed_ground ht,smul_mulVec,one_mulVec]
  simp only [mulVec_add,mulVec_smul,reversed_ground ht]
  module

theorem loss_eq (ht : 0 < t) (n : ℕ) :
    loss t n = 2*value t n * (u t n ⬝ᵥ response t n) := by
  have e := congrArg (fun w => u t n ⬝ᵥ w) (reverse_response ht n)
  rw [dotProduct_add,symm_dot (reversed_tr ht n),reversed_ground ht,add_dotProduct,
    smul_dotProduct,smul_dotProduct,dotProduct_smul,(ground ht n).unit] at e
  simp only [smul_eq_mul] at e
  rw [loss];linarith only [e]

theorem loss_potential (ht : 0 < t) (n : ℕ) :
    loss t n = 4*value t n * (source t n ⬝ᵥ potential t n) := by
  have e := symm_dot (mass_tr ht n) (response t n) (potential t n)
  rw [potential_eq ht,response_eq ht,smul_dotProduct,smul_eq_mul,
    dotProduct_comm (response t n)] at e
  rw [loss_eq ht,e];ring

theorem loss_range (ht : 0 < t) (n : ℕ) : loss t n ∈ Icc (0:ℝ) 1 := by
  constructor
  · rw [loss_eq ht]
    exact mul_nonneg (mul_nonneg (by norm_num) (value_pos ht n).le)
      (dotProduct_nonneg_of_nonneg (u_pos ht n) (response_pos ht n))
  · exact sub_le_self _ (mul_nonneg (by norm_num)
      (dotProduct_nonneg_of_nonneg (source_pos ht n) (response_pos ht n)))


end
end Theory.KitaevCut.Susceptibility
