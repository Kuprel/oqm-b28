import GreenPackN11

/-!
# Comparison of the scaled energies at eleven sites
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenPack
open Survival UnsolvedTargets GreenRows GreenTable Theory.KitaevCut.PackedCut
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

theorem energy11 (ha : 0 < α) (hab : α < β) (hb : β < 1/2) :
    α^2 * ringE β 8 ≤ β^2 * ringE α 8 := valid11.ring ha hab hb

end
end Theory.KitaevPauli.Ring.GreenPack
