import InsetArchPulse

/-!
# Verification of all large port matrices
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Arch
open Board Metal Ends Ends.Line Ends.Line.Rim Matrix
noncomputable section
variable {x : Arch} {w : Storage}

theorem Checked.bounds (h : x.Checked w) :
    ((4*(x.ports.cap+100000*radius) ≤ radix ∧ 4*(x.charge.cap+x.den*radius) ≤ radix) ∧
    29000 ≤ x.weight) ∧ x.weight ≤ 40000 := by
  simpa only [secure,Bool.and_eq_true,decide_eq_true_eq] using h.cap

theorem Ready.shift (h : x.Ready) (d : Bool) :
    Near x.big x.big (x.shift d) rate (x.model.shift d) (1/2^149) := by
  have hr : 0 < (100000:ℕ) := by decide
  have hz := (Near.blank x.small x.big scale_pos).widen (b := 1/2^149) (by norm_num)
  have hm := h.mask.widen (b := 1/2^149) (by norm_num)
  have hl := x.selector.widen (b := 1/2^149) (by norm_num)
  exact Near.stack x.a.left (((h.base d).widen (by norm_num)).promote hr)
    ((choose_near d hz hl).promote hr) ((choose_near d hl hz).promote hr) (h.push d)
    ((choose_near d hm hz).promote hr) ((choose_near d hz hm).promote hr)
    ((h.rear d).promote hr)

theorem Ready.ports (h : x.Ready) :
    Near x.big x.big.extra x.ports rate x.model.system.ports.root (1/2^149) :=
  Near.ports (a := x.model.system)
    ((h.seed.widen (b := 1/2^149) (by norm_num)).promote (by decide : 0 < 100000))
    (h.shift false) (h.shift true)

theorem Ready.port (h : x.Ready) (g : x.Checked w) (hw : w.Checked x.dim) :
    Near x.big x.big.extra (w.root x.dim) scale x.model.system.ports.root Storage.tiny := by
  exact (h.ports.snap_to hw.fp scale_pos (by decide : 0 < 100000)
    (by decide : 0 < 2^54) (by decide) g.bounds.1.1.1 g.roots).widen
      (by norm_num [scale,Storage.tiny])

end
end Theory.KitaevCut.Inset.Machine.Iron.Arch
