import ReturnEstimate

/-!
# Return from the vacuum for a shifted squared charge
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Return
open Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}


def mass (t : ℝ) (n : ℕ) : ℝ := ((n:ℝ)+1)*(3+t)^2

def kernel (t : ℝ) (n : ℕ) : Mat n := step t n + ((n:ℝ)+1) • (1 : Mat n)

def top (t : ℝ) (n : ℕ) : ℝ := mass t n - (t * signal t n)^2

def count (t : ℝ) (n m : ℕ) : ℝ :=
  let x := kernel t n ^ m *ᵥ blank n
  x ⬝ᵥ x

theorem mass_pos (ht : 0 < t) (n : ℕ) : 0 < mass t n := by
  unfold mass
  positivity

theorem top_eq (t : ℝ) (n : ℕ) : top t n = rate t n + ((n:ℝ)+1) := by
  unfold top mass rate height level
  field_simp
  ring

theorem top_pos (ht : 0 < t) (n : ℕ) : 0 < top t n := by
  rw [top_eq]
  exact add_pos (rate_pos ht n) (by positivity)

theorem symmetry (ht : 0 < t) (n : ℕ) : (kernel t n)ᵀ = kernel t n := by
  simp [kernel,step_symm ht]

theorem expansion (ht : 0 < t) (x : Cube n → ℝ) :
    x ⬝ᵥ (kernel t n *ᵥ x) = mass t n * (x ⬝ᵥ x) - q (arm t n) x := by
  rw [kernel,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,
    smul_eq_mul,step_form ht,mass,height]
  ring

theorem semidefinite (ht : 0 < t) (x : Cube n → ℝ) : 0 ≤ x ⬝ᵥ (kernel t n *ᵥ x) := by
  rw [kernel,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  exact add_nonneg (step_pos ht x) (mul_nonneg (by positivity) (dot_self_nonneg x))

theorem ceiling (ht : 0 < t) (x : Cube n → ℝ) :
    x ⬝ᵥ (kernel t n *ᵥ x) ≤ top t n * (x ⬝ᵥ x) := by
  obtain ⟨_,_,h⟩ := exists_arm ht n
  have hl := h.least x
  rw [signed_signal ht h] at hl
  rw [expansion ht,top,sub_mul]
  exact sub_le_sub_left hl _

theorem sandwich (ht : 0 < t) (n m : ℕ) :
    top t n ^ (2*m) ≤ (2:ℝ)^n * count t n m ∧ count t n m ≤ top t n ^ (2*m) := by
  obtain ⟨u,s,hu⟩ := exists_arm ht n
  obtain ⟨w,hw,h₁,h₂⟩ := seed ht hu
  have he : kernel t n *ᵥ w = top t n • w := by
    rw [kernel,add_mulVec,smul_mulVec,one_mulVec,step_eigen ht hu h₁,← add_smul,top_eq]
  constructor
  · apply iter_ge (symmetry ht _) (top_pos ht _) he hw
    simpa [blank] using h₂
  · exact iter_le (top_pos ht _) (symmetry ht _) (semidefinite ht) (ceiling ht)
      (x := blank n) (by simp [blank]) _

theorem entry (ht : 0 < t) (n m : ℕ) :
    count t n m = (kernel t n ^ (2*m)) (vac n) (vac n) := by
  have hs : (kernel t n ^ m)ᵀ = kernel t n ^ m := by
    rw [Matrix.transpose_pow,symmetry ht]
  simp only [count,symm_dot hs,mulVec_mulVec,← pow_add,← two_mul]
  simp [blank]

end
end Theory.KitaevCut.Return
