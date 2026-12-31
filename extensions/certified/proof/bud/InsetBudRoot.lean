import InsetBudCost

/-!
# Putting the root terms together
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6800
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Metal Matrix Board Minor Ends Ends.Line
open Ends.Line.Rim
open Guard (Rows)
noncomputable section
namespace Bud
open Spur
variable {N : Type} [Fintype N] {s : Frame N} {x y : Arch} {w : Lamp} {a : Spur}
    {d : Relay} {H X : Rows} {z : Bool → Rows}
    {T : N → Line.Triple (Fin x.n) (Fin y.n)}
    {P : N → Matrix (High x.model.l (Fin x.n) (Rotor.Keys x.m)) (Fin y.n) ℝ}

variable {V : N → Matrix (Fin x.n) (Fin y.n) ℝ}
    (g : Checked w x y s.n a d H) (h : y.Ready) (hm : 0 < y.n)
    (hv : y.u.Checked y.n) (hs : y.model.Yᵀ = y.model.Y)
    (hf : Near (level x y.n) s (slab s.n a.F) scale
      (bundle fun t => direction x (T t)) (1/2^138))
    (he : Near (point x y.n) s (slab s.n H) scale (bundle V) (1/2^150))
    (hz : Near (lastLevel x y.n) s (slab s.n (d.diff s.n)) scale
      (bundle fun t => x.model.side.crossingDir y.model.a (T t).x) (1/2^159))

include g h hm hv hs hf he hz in
theorem Checked.demand (hx : x.Ready) (f : a.Checked x y.n s.n d X z)
    (ho : x.a.s.vacuum < x.n) (hn : x.dim ≤ 300)
    (hp : Near (level x y.n) s (slab s.n w.lam) scale (bundle P) 0)
    (hb : Fits (x.dim*y.n) s.n (slab s.n w.p)) :
    Near (level x y.n) s (slab s.n w.p) scale
      (bundle fun t => Lamp.demand x.model.system (P t) (load x y (T t) (V t))) (1/2^124) := by
  have ht := g.pull_near hx f ho hn hm hp
  have hc := g.cost_near h hm hv hs hf he hz
  have h2 : 0 < (2:ℕ) := by decide
  have hq := (ht.promote h2).sub (hc.smul 1 h2)
  rw [one_scale] at hq
  erw [bundle_scale,Lamp.bundle_sub] at hq
  have hr := hq.snap_to (u := scale) (v := scale*2) hb scale_pos (by decide)
    (by decide : 0 < (2^264:ℕ)) (by decide) g.cap g.root
  have ht' := hr.widen root_loss
  have h1 : ((1:ℤ):ℝ)/(2:ℕ) = 1/2 := by norm_num
  rw [h1] at ht'
  exact ht'

theorem generate {b : Block} {u : Storage} {pay : Rows}
    (g : Checked w x y s.n a d H)
    (hc : w.Checked b u y.u pay x.dim x.n y.n s.n)
    (f : a.Checked x y.n s.n d X z)
    (h1 : x.Ready) (h2 : y.Ready) (hm : 0 < y.n) (hn : x.dim ≤ 300)
    (ho : x.a.s.vacuum < x.n) (hw : x.weight ≤ 100000)
    (hv : y.u.Checked y.n) (hs : y.model.Yᵀ = y.model.Y)
    (hl : d.Linked x.k x.n y.n s.n x.c.B y.c.A x.b.Tt X)
    (gd : d.Checked x.k y.n s.n)
    (hp : smallNear x y.n s X (fun t => (T t).x) (1/2^223))
    (hj : ∀ v, smallNear x y.n s (z v) (fun t => (T t).z v) (1/2^223))
    (hc' : Near (point x y.n) s (slab s.n H) scale (bundle V) (1/2^150))
    (hd : Near (lastLevel x y.n) s (slab s.n (d.diff s.n)) scale
      (bundle fun t => x.model.side.crossingDir y.model.a (T t).x) (1/2^159)) :
    Near (level x y.n) s (slab s.n w.p) scale
      (bundle fun t => Lamp.demand x.model.system
        ((w.picked b x.small y.small x.big s).P t) (load x y (T t) (V t))) (1/2^124) := by
  have hf := hl.drive_near (p := x.aux) (q := x.small) (r := y.small) (s := s)
    gd h1.short hm h1.Tt h1.Tt_cap hp
  have ht := (f.parts h1 hm hp hj).ready hf f hw
  exact g.demand h2 hm hv hs ht hc' hd h1 f ho hn
    (hc.major (a := x.small) (p := x.big) (r := y.small) (s := s)) hc.fp

end Bud
end
end Theory.KitaevCut.Inset.Machine.Iron
