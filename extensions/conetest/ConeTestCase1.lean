import ConeTestRun

/-!
# Two-coupling certificate on 1 free bits
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.ConeTest
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

set_option maxHeartbeats 40000000

def pack1 : Cube 1 → ℕ :=
  (split (leaf 0x0)
  (leaf 0x8e0d1eb40000000000))

theorem run1 : run 98 174 pack1 = true := by decide +kernel

theorem size1 : StrictMonoOn (fun x => x * signal x 1) (Icc (98/1000) (174/1000)) :=
  monotone_of_run _ run1

end
end Theory.KitaevCut.ConeTest
