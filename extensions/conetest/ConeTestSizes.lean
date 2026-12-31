import ConeTestGlobal
import ConeTestCase1
import ConeTestCase2
import ConeTestCase3
import ConeTestCase4
import ConeTestCase5
import ConeTestCase6
import ConeTestCase7

/-!
# The verified finite range and the remaining comparison
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.ConeTest
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem from_check {j : ℕ} (Y : Cube j → ℕ) (h : run 98 174 Y = true) :
    ∃ X : Mat j, Cert (98/1000) (174/1000) X := by
  have h1 := checked _ h
  refine ⟨witness (unpack Y),?_⟩
  norm_num at h1 ⊢
  exact h1

theorem through (hn : 1 ≤ n) (hn' : n ≤ 7) :
    ∃ X : Mat n, Cert (98/1000) (174/1000) X := by
  interval_cases n
  · exact from_check _ run1
  · exact from_check _ run2
  · exact from_check _ run3
  · exact from_check _ run4
  · exact from_check _ run5
  · exact from_check _ run6
  · exact from_check _ run7

theorem range_strict (hn : 1 ≤ n) (hn' : n ≤ 7) :
    StrictMonoOn (fun x => x * signal x n) (Icc (98/1000) (174/1000)) := by
  obtain ⟨X,hX⟩ := through hn hn'
  exact ConeTest.strict (by norm_num) hX

end
end Theory.KitaevCut.ConeTest
