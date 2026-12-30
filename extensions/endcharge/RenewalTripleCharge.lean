import RenewalMiddleCharge

/-!
# The charge on three consecutive factors

A virtual bit one is appropriate at the second join if the left
prefix is empty or ends in one. In the absence of a middle word this
bit acts directly on the suffix.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

def highEnd (f : Series) := endOne f + f [] • empty
def lowEnd (f : Series) := f - highEnd f

theorem plus_three (e : ℝ) (a f b : Series) :
    plus e (a ⋆ᵣ f ⋆ᵣ b) =
      plus e a ⋆ᵣ f ⋆ᵣ b +
      grade a ⋆ᵣ plus e f ⋆ᵣ b +
      grade a ⋆ᵣ grade f ⋆ᵣ charge e b +
      (2 : ℝ) • (grade a ⋆ᵣ endOne (grade f) ⋆ᵣ toggle b) -
      (2 : ℝ) • (lowEnd (grade a) ⋆ᵣ toggle f ⋆ᵣ b) +
      (2 * f []) • (highEnd (grade a) ⋆ᵣ toggle b) := by
  simp only [plus,charge_mul,toggle_mul,lowEnd,highEnd,grade_nil,Renewal.mul_add,
    Renewal.add_mul,Renewal.sub_mul,Renewal.smul_mul,Renewal.mul_smul,empty_mul]
  funext w
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem grade_twice (u : Series) : grade (grade u) = u := by
  funext w
  rw [grade,grade,← _root_.mul_assoc,sign_square,one_mul]

theorem grade_endOne (u : Series) : grade (endOne u) = endOne (grade u) := by
  funext w
  simp only [grade,endOne]
  split <;> simp

theorem grade_along {s : ℝ} {v : Series} (hv : Pure s v) (n : ℕ) (f : Series) :
    along n v (grade f) = s * along n v f := by
  have h : v * grade f = s • (v*f) := by
    funext w
    simp only [Pi.mul_apply,grade,Pi.smul_apply,smul_eq_mul]
    rw [_root_.mul_left_comm,← _root_.mul_assoc,hv.at_word,_root_.mul_assoc]
  rw [along_eq,along_eq,h,nodes_smul]

theorem grade_triplet {s : ℝ} {v : Series} (hv : Pure s v) (n : ℕ) (a f b : Series) :
    along n v (grade a ⋆ᵣ grade f ⋆ᵣ b) = s * along n v (a ⋆ᵣ f ⋆ᵣ grade b) := by
  rw [← grade_along hv,grade_mul,grade_mul,grade_twice]

end
end Theory.KitaevCut.Renewal.Ends
