import InsetHubRead

/-!
# Accuracy of every block used in a long transition
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Hub.Facts
open Metal Board Minor Matrix Ends Ends.Line Rotor
noncomputable section
variable {b : Hub} {a : Rotor} {z : Shell.Rect} {f : Low} {v : Motion}
    {c : Relay} {u : Storage} {n m : ℕ} (h : b.Facts a z f v c u n m)
include h

theorem capT : Box ((slab (88+m) v.T).mat (Frame.ord n) (layout m) scale) 4 :=
  cap_four fun i hi => (h.aux.atRead i hi).1

theorem capY : Box ((slab n f.Y).mat (Frame.ord n) (Frame.ord n) scale) 4 :=
  cap_four fun i hi => (h.low.atRow i hi).1.1.1.1.1.1

theorem capB : Box ((slab 1 f.b).mat (Frame.ord n) Frame.single scale) 4 := by
  have ht := clipped_box (p := Frame.ord n) (q := Frame.single)
    (fun i hi => (h.low.atRow i hi).1.1.1.1.1.2) (by decide) (by decide)
  exact ht.weaken (by norm_num [scale])

theorem capA (d : Bool) :
    Box ((slab n (c.A d)).mat (Frame.ord n) (Frame.ord n) scale) 4 :=
  cap_four (h.system.a d)

theorem U : Near (Frame.ord n) (Frame.ord n) (slab n b.U) scale
    (a.spec n m).U (1/2^158) := by
  have ht := h.checked.mirror
  simp only [mirror,Bool.and_eq_true] at ht
  have hp : (layout m).n ≤ 120 := h.height
  apply (h.unpack.round_prod h.Tt (hp.trans (by decide)) h.unpack.raw_box
    (cap_four fun i hi => (ht i hi).1) h.checked.U).widen
  exact (add_le_add_left (error_order hp (by positivity) (by positivity)
    (by positivity) (by positivity)) _).trans (by norm_num [error,residue])

theorem V : Near (layout m) (Frame.ord n) (slab n b.V) scale
    (a.spec n m).V (1/2^159) := by
  have hp : (Frame.ord n).n ≤ 40 := h.short
  apply (h.unpack.round_trans h.low.weight (hp.trans (by decide)) h.unpack.raw_box
    h.capY h.checked.V).widen
  exact (add_le_add_left (error_order hp (by positivity) (by norm_num) (by positivity)
    (by norm_num)) _).trans (by norm_num [error,residue])

theorem TV : Near (Frame.ord n) (Frame.ord n) (slab n b.TV) scale
    (a.T n m * (a.spec n m).V) (1/2^150) := by
  have hp : (layout m).n ≤ 120 := h.height
  apply (h.aux.view.round_prod h.V (hp.trans (by decide)) h.capT h.V.raw_box
    h.checked.TV).widen
  exact (add_le_add_left (error_order hp (by positivity) (by positivity)
    (by positivity) (by positivity)) _).trans (by norm_num [error,residue])

theorem Ub : Near (Frame.ord n) Frame.single (slab 1 b.Ub) scale
    ((a.spec n m).U * (a.s.basis n).initial) (1/2^150) :=
  h.U.short_prod (h.low.seed.widen (by norm_num)) h.short h.capB h.checked.Ub

theorem Vb : Near (layout m) Frame.single (slab 1 b.Vb) scale
    ((a.spec n m).V * (a.s.basis n).initial) (1/2^150) :=
  (h.V.widen (by norm_num : (1:ℝ)/2^159 ≤ 1/2^158)).short_prod
    (h.low.seed.widen (by norm_num)) h.short h.capB h.checked.Vb

theorem UA (d : Bool) : Near (Frame.ord n) (Frame.ord n) (slab n (b.UA d)) scale
    ((a.spec n m).U * (a.s.basis n).trans d) (1/2^150) :=
  h.U.short_prod (h.low.trans d) h.short (h.capA d) (h.checked.UA d)

theorem VA (d : Bool) : Near (layout m) (Frame.ord n) (slab n (b.VA d)) scale
    ((a.spec n m).V * (a.s.basis n).trans d) (1/2^150) :=
  (h.V.widen (by norm_num : (1:ℝ)/2^159 ≤ 1/2^158)).short_prod
    (h.low.trans d) h.short (h.capA d) (h.checked.VA d)

theorem AA (d : Bool) :
    Near (Frame.ord n) (Frame.ord n) (slab n (b.AA d)) scale
      ((a.s.basis n).trans d * (a.s.basis n).trans false) (1/2^188) := by
  have hp : (Frame.ord n).n ≤ 40 := h.short
  apply ((h.low.trans d).round_prod (h.low.trans false) (hp.trans (by decide))
    (h.capA d) (h.capA false) (h.checked.AA d)).widen
  exact (add_le_add_left (error_order hp (by positivity) (by positivity)
    (by positivity) (by positivity)) _).trans (by norm_num [error,residue])

theorem Two :
    Near (Frame.ord n) (Frame.ord n) (slab n b.Two) scale
      ((a.s.basis n).trans true * (a.s.basis n).trans true) (1/2^188) := by
  have hp : (Frame.ord n).n ≤ 40 := h.short
  apply ((h.low.trans true).round_prod (h.low.trans true) (hp.trans (by decide))
    (h.capA true) (h.capA true) h.checked.Two).widen
  exact (add_le_add_left (error_order hp (by positivity) (by positivity)
    (by positivity) (by positivity)) _).trans (by norm_num [error,residue])

end
end Theory.KitaevCut.Inset.Machine.Iron.Hub.Facts
