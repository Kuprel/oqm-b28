import InsetGuardAll
import InsetGuardResidual
import InsetSeedPoint

/-!
# The 1,115-state series at ε = 0.12943
-/

set_option autoImplicit false
set_option maxRecDepth 10000
namespace Theory.KitaevCut.Inset.Machine.Guard
open Machine.Dyadic Ends.Automata KitaevLimit Set
noncomputable section

def machine := actual accepted (12943/100000)

theorem seeded : machine.Seed (12943/100000) 1.0125 :=
  accepted.seed _ _ _ windowData_positive

theorem ends : machine.Ends := accepted.ends _

theorem series : machine.W = start₁ := accepted.eq_series _

theorem weighted : Weighted 1.0125 start₁ := accepted.weighted _

theorem decay : Decays start₁ := weighted.decay (by norm_num)

def runs : Runs start₁ := accepted.runs (12943/100000)

def Remaining := Estimate accepted (12943/100000) 4.562e-9 1e-26 2.001e-33

theorem estimate (a : Remaining) : AtMost 1.0125 4.562e-9 (G (12943/100000) start₁) :=
  NewTest.norm (Estimate.test a)

structure Input where
  residual : Remaining
  low : VerifiedAt (12943/100000) 1.01175 WindowPoint.low start₁ false
  high : VerifiedAt (12943/100000) 1.0125 WindowPoint.high start₁ true

theorem Input.proves (a : Input) : Dyadic.Second :=
  ⟨Estimate.test a.residual,a.low,a.high⟩

theorem Input.result (a : Input) :
    densityE (100000/212943) = 0 ∧
    ∀ n, NegativeAt (12943/100000) n ∧ (D (12943/100000) n).det ≠ 0 :=
  a.proves.result

theorem Input.sites_503 (a : Input) :
    NegativeAt (12943/100000) 502 ∧ (D (12943/100000) 502).det ≠ 0 :=
  a.proves.sites_503

theorem Input.first_zero (a : Input) {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    p ≤ 100000/212943 ∧ p < 0.46961 := a.proves.first_zero hp

end
end Theory.KitaevCut.Inset.Machine.Guard
