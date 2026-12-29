import ProofAudit
import FloorRows
import FloorInterval
import Bound46010

/-! All nonnegative zeros lie strictly above 0.46013. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.SpinAdvance
open Batched46010 Filter Set
open KitaevSpin (DensityBound)
open scoped Topology

theorem extra : DensityBound 0.4601 0.46013 :=
  KitaevBatch.Next.interval (n := 11) (p := p) (w := w) (a := virtualLo) (b := hi)
    (g := factorNext) (c := fastNext) (by decide)
    layout_ok witness_ok validHi hi_ok validNext cacheNext rowsNext

theorem covered : DensityBound 0 0.46013 :=
  KitaevSpin46010.covered.join extra

theorem pauli {α : ℝ} (h : α ∈ Icc 0 (0.46013 : ℝ)) {E : ℕ → ℝ}
    (g : ∀ n, KitaevPauli.sumGround (n+3) α (E n)) :
    ∃ e : ℝ, Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧ 1 / 10^55 < e :=
  covered.pauli_limit (by norm_num) h g

theorem zero_gt {p : ℝ} (hp : 0 ≤ p) (hz : KitaevPauli.restored p) :
    p > 0.46013 :=
  covered.pauli_zero_gt (by norm_num) hp hz

end Theory.SpinAdvance

#audit_theorem Theory.SpinAdvance.extra
#audit_theorem Theory.SpinAdvance.covered
#audit_theorem Theory.SpinAdvance.pauli
#audit_theorem Theory.SpinAdvance.zero_gt
