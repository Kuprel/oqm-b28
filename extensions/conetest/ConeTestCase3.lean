import ConeTestRun

/-!
# Two-coupling certificate on 3 free bits
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.ConeTest
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

set_option maxHeartbeats 40000000

def pack3 : Cube 3 → ℕ :=
  (split (split (split (leaf 0x60f8a2520000000000000000000000000000000060f88fb30007c3143c00695a9f420000000000)
  (leaf 0xa3446a70001a259e9008e9aaf1c00000000000000000000000000129e0000000000))
  (split (leaf 0x7b0890cc000000000000000000000000000000019722ce330000018e990000000000)
  (leaf 0x18e990000000000)))
  (split (split (leaf 0x122e1ccef50000000000)
  (leaf 0xc770416600000000000000000000000000000004cc8fc9040000000000))
  (split (leaf 0x0)
  (leaf 0x8e8595d8000a3446a70000018e9900000000000000000000000000000000000000000000000000))))

theorem run3 : run 98 174 pack3 = true := by decide +kernel

theorem size3 : StrictMonoOn (fun x => x * signal x 3) (Icc (98/1000) (174/1000)) :=
  monotone_of_run _ run3

end
end Theory.KitaevCut.ConeTest
