import GreenTableN3
import GreenTableN4
import GreenTableN5
import GreenTableN6
import GreenTableN7
import GreenTableN8
import GreenTableN9
import GreenTableN10

/-!
# Periodic energy comparison through 10 sites
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenTable
open Survival UnsolvedTargets GreenRows
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

theorem rings10 (hb : n+3 ≤ 10) : GreenRows.Valid n := by
  have hn : n ≤ 7 := by omega
  interval_cases n
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8
  · exact valid9
  · exact valid10

theorem energy10 (hm : n+3 ≤ 10) (ha : 0 < α) (hab : α < β) (hb : β < 1/2) :
    α^2 * ringE β n ≤ β^2 * ringE α n := (rings10 hm).ring ha hab hb

end
end Theory.KitaevPauli.Ring.GreenTable
