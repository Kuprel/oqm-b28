import InsetSeedTests
import InsetSeedEarlierData
import InsetSeedWindowData

/-!
# The two starting series at radii 1.01175 and 1.0125

The parity and empty-coefficient statements use the concrete integer
data. The residual and point implications state the remaining inputs
separately.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Dyadic
open KitaevLimit Set
noncomputable section

def start₀ : Series := earlierData.W 962 (647/5000)
def start₁ : Series := windowData.W 1115 (12943/100000)

theorem parity₀ : grade start₀ = start₀ := earlierData.even _ _
theorem parity₁ : grade start₁ = start₁ := windowData.even _ _

theorem empty₀ : start₀ [] = 647/10000 := by
  rw [start₀,Data.empty _ _ _ earlierData_positive]
  norm_num

theorem empty₁ : start₁ [] = 12943/200000 := by
  rw [start₁,Data.empty _ _ _ windowData_positive]
  norm_num

def OldTest := Residual earlierData 962 (647/5000) 5.119e-9 1e-24 2.001e-29
def NewTest := Residual windowData 1115 (12943/100000) 4.562e-9 1e-26 2.001e-33

theorem OldTest.norm (h : OldTest) : AtMost 1.0125 5.119e-9 (G (647/5000) start₀) :=
  Residual.bound h earlierData_positive (by norm_num) Defect.earlier_margin

theorem NewTest.norm (h : NewTest) : AtMost 1.0125 4.562e-9 (G (12943/100000) start₁) :=
  Residual.bound h windowData_positive (by norm_num) Defect.window_margin

def First : Prop := Verified earlierData 962 (647/5000) 5.119e-9 1e-24 2.001e-29
  Inset.Point.low Inset.Point.high

def Second : Prop := Verified windowData 1115 (12943/100000) 4.562e-9 1e-26 2.001e-33
  WindowPoint.low WindowPoint.high

theorem First.data (h : First) : Defect.Earlier := Verified.input h earlierData_positive

theorem Second.data (h : Second) : Defect.Window := Verified.input h windowData_positive

theorem First.zero (h : First) : densityE (5000/10647) = 0 := h.data.zero

theorem Second.result (h : Second) :
    densityE (100000/212943) = 0 ∧
    ∀ n, NegativeAt (12943/100000) n ∧ (D (12943/100000) n).det ≠ 0 :=
  h.data.result

theorem Second.sites_503 (h : Second) :
    NegativeAt (12943/100000) 502 ∧ (D (12943/100000) 502).det ≠ 0 :=
  h.result.2 502

theorem Second.first_zero (h : Second) {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    p ≤ 100000/212943 ∧ p < 0.46961 := h.data.first_zero hp

end
end Theory.KitaevCut.Inset.Machine.Dyadic
