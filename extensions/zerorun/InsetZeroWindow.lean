import InsetZeroApprox
import InsetZeroAll
import InsetGuardPoint

/-!
# The concrete initial and final controls at ε = 0.12943
-/

set_option autoImplicit false
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.Inset.Machine.ZeroRun
open Guard Matrix
noncomputable section

theorem row_verified (i : Fin 1115) :
    |position accepted machine.p i - approx 1115 proposed.row i| ≤ 1/2^180 :=
  close_row accepted checked i

theorem col_verified (i : Fin 1115) :
    |machine.q (accepted.basis i) - approx 1115 proposed.col i| ≤ 1/2^180 :=
  close_col accepted checked i

theorem controls_verified (i : Fin 1115) :
    |position accepted machine.p i| ≤ 65 ∧ |machine.q (accepted.basis i)| ≤ 65 :=
  controls accepted checked i

theorem vectors_verified (i : Fin 1115) :
    |position accepted machine.a i| ≤ 2 ∧ |machine.b (accepted.basis i)| ≤ 1 := by
  unfold machine
  rw [start,basis_output]
  exact ⟨head_bound checked i,(checked.vector i).2.2.2⟩

end
end Theory.KitaevCut.Inset.Machine.ZeroRun
