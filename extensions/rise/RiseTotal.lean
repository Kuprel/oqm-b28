import ProofAudit
import RiseRows
import RiseInterval
import FloorTotal
import TestLo460135
import Layout460135
import Witness460135

/-! All nonnegative zeros lie strictly above 0.460135. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.SpinRise
open Batched460135 Filter Set
open KitaevSpin (DensityBound)
open scoped Topology

theorem extra : DensityBound 0.46013 0.460135 :=
  KitaevBatch.Advance.interval (n := 11) (p := p) (w := w) (a := virtualLo) (b := lo)
    (g := factorNext) (c := fastNext) (by decide)
    layout_ok witness_ok validLo lo_ok validNext cacheNext rowsNext

theorem covered : DensityBound 0 0.460135 :=
  SpinAdvance.covered.join extra

theorem pauli {α : ℝ} (h : α ∈ Icc 0 (0.460135 : ℝ)) {E : ℕ → ℝ}
    (g : ∀ n, KitaevPauli.sumGround (n+3) α (E n)) :
    ∃ e : ℝ, Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧ 1 / 10^55 < e :=
  covered.pauli_limit (by norm_num) h g

theorem zero_gt {p : ℝ} (hp : 0 ≤ p) (hz : KitaevPauli.restored p) :
    p > 0.460135 :=
  covered.pauli_zero_gt (by norm_num) hp hz

end Theory.SpinRise

#audit_theorem Theory.SpinRise.extra
#audit_theorem Theory.SpinRise.covered
#audit_theorem Theory.SpinRise.pauli
#audit_theorem Theory.SpinRise.zero_gt
