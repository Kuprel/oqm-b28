import GreenTableRings
import GreenPackEleven
import GreenPackN12

/-!
# All periodic rings through twelve sites
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenPack
open Survival UnsolvedTargets GreenRows GreenTable Theory.KitaevCut.PackedCut
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

theorem rings12 (hb : n+3 ≤ 12) : GreenRows.Valid n := by
  by_cases h : n+3 ≤ 10
  · exact GreenTable.rings10 h
  rcases show n = 8 ∨ n = 9 by omega with rfl|rfl
  · exact valid11
  · exact valid12

theorem energy12 (hm : n+3 ≤ 12) (ha : 0 < α) (hab : α < β) (hb : β < 1/2) :
    α^2 * ringE β n ≤ β^2 * ringE α n := (rings12 hm).ring ha hab hb

end
end Theory.KitaevPauli.Ring.GreenPack
