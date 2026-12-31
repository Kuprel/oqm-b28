import InsetGlowSource

/-!
# Mixed effects on the central directions, in both orientations
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8500
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Arch.Ready
open Matrix Metal Ends Ends.Line Board Minor
open Guard (Rows)
noncomputable section
variable {N : Type} [Fintype N] {s : Frame N} {x y : Arch} {d : Relay}
    {X : Rows} {V : N → Matrix (Fin x.n) (Fin y.n) ℝ}

theorem Tt_cap (h : x.Ready) :
    Box ((slab x.n x.b.Tt).mat x.aux x.small scale) 64 := by
  have ht := h.checked.mirror
  simp only [Hub.mirror,Bool.and_eq_true] at ht
  exact (cap_four (p := x.aux) (q := x.small) (A := x.b.Tt) fun i hi => (ht i hi).1).weaken (by norm_num)

theorem small_step (h : x.Ready) (t : Bool) :
    Near x.small x.small (slab x.n (x.c.A t)) scale (x.model.a.trans t) (1/2^218) :=
  (h.low.trans t).widen (by norm_num)

theorem cross (h : x.Ready) (w : y.Ready)
    (hlink : d.Linked x.k x.n y.n s.n x.c.B y.c.A x.b.Tt X)
    (g : d.Checked x.k y.n s.n) (hy : 0 < y.n)
    (ha : Strong x.model.b) (hb : Strong y.model.a)
    (hx : Near (x.small.times y.small) s (slab s.n X) scale (bundle V) (1/2^223)) :
    Near (x.aux.times y.small) s (slab s.n (d.diff s.n)) scale
      (bundle fun t => x.model.side.crossingDir y.model.a (V t)) (1/2^159) :=
  hlink.solve (p := x.aux) (q := x.small) (r := y.small) (s := s)
    g (h.height.trans (by decide)) h.short (w.short.trans (by decide)) hy
    h.aux.trans w.small_step ha hb h.Tt h.Tt_cap hx

theorem mid_drive (h : x.Ready)
    (hlink : d.Linked x.n x.n y.n s.n x.c.A y.c.A x.f.Y X)
    (g : d.Checked x.n y.n s.n) (hy : 0 < y.n)
    (hx : Near (x.small.times y.small) s (slab s.n X) scale (bundle V) (1/2^223)) :
    Near (x.small.times y.small) s (slab s.n d.F) scale
      (bundle fun t => x.model.Y * V t) (1/2^202) :=
  hlink.drive_near (p := x.small) (q := x.small) (r := y.small) (s := s)
    g h.short hy (h.low.weight.widen (by norm_num)) h.capY hx

theorem mid (h : x.Ready) (w : y.Ready)
    (hlink : d.Linked x.n x.n y.n s.n x.c.A y.c.A x.f.Y X)
    (g : d.Checked x.n y.n s.n) (hy : 0 < y.n)
    (ha : Strong x.model.a) (hb : Strong y.model.a)
    (hx : Near (x.small.times y.small) s (slab s.n X) scale (bundle V) (1/2^223)) :
    Near (x.small.times y.small) s (slab s.n (d.diff s.n)) scale
      (bundle fun t => effect (mixedInverse x.model.a y.model.a - 1)
        (x.model.Y * V t)) (1/2^159) :=
  hlink.solve (p := x.small) (q := x.small) (r := y.small) (s := s)
    g (h.short.trans (by decide)) h.short (w.short.trans (by decide)) hy
    h.small_step w.small_step ha hb (h.low.weight.widen (by norm_num)) h.capY hx

end
end Theory.KitaevCut.Inset.Machine.Iron.Arch.Ready
