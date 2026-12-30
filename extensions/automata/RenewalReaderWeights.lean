import RenewalReaderProduct

/-!
# Grading, length weights and a geometric zero run
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Automata
open Matrix Galerkin Transfer
noncomputable section

namespace Rep
variable {f : Series}

def weighted (a : Rep f) (r : ℝ) : Rep (coord r f) := by
  let A : Reader := { a.A with step := fun c => r • a.A.step c }
  let F (z : A.E) := coord r (a.A.read z)
  have hn (z : A.E) : F z [] = A.obs z := by
    change r^0 * a.A.obs z = a.A.obs z
    simp
  have ht (c : Bool) (z : A.E) : tailAt c (F z) = F (A.step c z) := by
    change tailAt c (coord r (a.A.read z)) = coord r (a.A.read (r • a.A.step c z))
    rw [coord_tail,Reader.read_head,map_smul,coord_smul]
  exact ⟨A,a.z,(A.identifies F hn ht _).trans (congrArg (coord r) a.spec)⟩

def graded (a : Rep f) : Rep (grade f) := by
  let A : Reader := { a.A with step := fun c => if c then -a.A.step c else a.A.step c }
  let F (z : A.E) := grade (a.A.read z)
  have ht (c : Bool) (z : A.E) : tailAt c (F z) = F (A.step c z) := by
    cases c
    · exact tailAt_grade0 _
    change tailAt true (grade (a.A.read z)) = grade (a.A.read (-a.A.step true z))
    rw [tailAt_grade1,Reader.read_head,map_neg]
    funext w
    simp [grade]
  exact ⟨A,a.z,(A.identifies F (fun _ => grade_nil _) ht _).trans (congrArg grade a.spec)⟩

def strip (r : ℝ) : Rep (zeroStrip r) := by
  let A : Reader :=
    { E := ℝ
      step := fun c => if c then 0 else r⁻¹ • LinearMap.id
      obs := LinearMap.id }
  let F (z : A.E) := (show ℝ from z) • zeroStrip r
  have ht (c : Bool) (z : A.E) : tailAt c (F z) = F (A.step c z) := by
    cases c
    · change tailAt false ((show ℝ from z) • zeroStrip r) = (r⁻¹ * z) • zeroStrip r
      rw [tailAt_smul,strip_bit,smul_smul,mul_comm]
    · change tailAt true ((show ℝ from z) • zeroStrip r) = (0 : ℝ) • zeroStrip r
      rw [tailAt_smul,strip_high,smul_zero,zero_smul]
  exact ⟨A,1,(A.identifies F (fun z => mul_one (show ℝ from z)) ht _).trans (one_smul ℝ _)⟩

end Rep

end
end Theory.KitaevCut.Renewal.Ends.Automata
