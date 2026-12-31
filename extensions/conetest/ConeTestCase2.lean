import ConeTestRun

/-!
# Two-coupling certificate on 2 free bits
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.ConeTest
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

set_option maxHeartbeats 40000000

def pack2 : Cube 2 → ℕ :=
  (split (split (leaf 0x129e0000000000)
  (leaf 0xa3446a7008e87247100000000000000000000))
  (split (leaf 0x7b0890cc0000000000019722ce330000000000)
  (leaf 0x0)))

theorem run2 : run 98 174 pack2 = true := by decide +kernel

theorem size2 : StrictMonoOn (fun x => x * signal x 2) (Icc (98/1000) (174/1000)) :=
  monotone_of_run _ run2

end
end Theory.KitaevCut.ConeTest
