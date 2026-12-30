import InsetMistActions
import InsetMistWing

/-!
# Three terms in the central form
-/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 7900
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Metal Matrix Board Minor Ends Ends.Line
open Guard (Rows)
noncomputable section
namespace Setting

variable {p : Setting} {N : Type} [Fintype N] {s : Frame N}
    {c : Mist} {d e : Wing} {R : Relay} {U V X : Rows} {T : N → Line.Triple I J}

def net (c : Mist) (d e : Wing) (n : ℕ) :=
  ((slab n d.D).add (slab n e.D)).sub ((slab n c.D).scale 4)

structure Images (p : Setting) (s : Frame N) (c : Mist) (T : N → Line.Triple I J) : Prop where
  heat : Near (i.times j) s (slab s.n c.H) scale
    (bundle fun t => p.sheet.corrected (T t)) (1/2^150)
  joined : Near (i.times j) s (slab s.n c.G) scale
    (bundle fun t => p.Y * (T t).x * p.Uᵀ + p.sheet.corrected (T t)) (1/2^149)
  vac : Near s s (slab s.n c.D) scale
    (paired (fun t => p.sheet.s.vac * (T t).x * p.U) (fun t => (T t).x)) (1/2^128)

theorem Known.images (h : p.Known) (hc : c.Checked i.n j.n s.n R U V X)
    (hu : Near j j (slab j.n U) scale p.U 0)
    (hu' : Box ((slab j.n U).mat j j scale) 4)
    (hv : Near i i (slab i.n V) scale p.sheet.s.vac 0)
    (hx : Near (i.times j) s (slab s.n X) scale (bundle fun t => (T t).x) (1/2^223))
    (hy : Near (i.times j) s (slab s.n R.F) scale
      (bundle fun t => p.Y * (T t).x) (1/2^202))
    (hd : Near (i.times j) s (slab s.n (R.diff s.n)) scale
      (bundle fun t => effect (mixedInverse p.a p.b - 1) (p.Y * (T t).x)) (1/2^159))
    (he : ∀ t, Sector p.a.tag p.b.tag 1 (T t).x) :
    p.Images s c T := by
  have hg := hu.widen (by norm_num : (0:ℝ) ≤ 1/2^223)
  have hb : p.Uᵀ = p.U := h.upper.sym
  have ha : p.Yᵀ = p.Y := h.low.sym
  have hq : j.n ≤ 40 := by decide
  have hr : 0 < j.n := by decide
  have hh := hc.hit_near (p := i) (q := j) hg hu' hq hr hd
  have hEq (t : N) : effect (mixedInverse p.a p.b - 1) (p.Y*(T t).x) * p.Uᵀ =
      p.sheet.corrected (T t) := by
    rw [hb]
    exact (even_effect h.front.stable h.back.stable ha hb (he t)).symm
  simp only [hEq] at hh
  have hj := hc.add_near (p := i) (q := j) hg hu' hq hr hy
  have hw := hc.pair_near (p := i) (q := j) hg hu' hq hr (by decide) hv hx
  rw [hb] at hw
  exact ⟨hh,hc.combined (p := i) (q := j) hj hh,hw⟩

theorem Images.middle {A B L' R' : Rows}
    (h : p.Images s c T)
    (hl : d.Checked i.n (Rotor.layout 26).n j.n s.n A c.H L')
    (hr : e.Checked j.n (Rotor.layout 0).n i.n s.n B (swapRows j.n i.n c.H) R')
    (ha : Near i (Rotor.layout 26) (slab (Rotor.layout 26).n A) scale
      (gram p.a p.front.b) (1/2^167))
    (hb : Near j (Rotor.layout 0) (slab (Rotor.layout 0).n B) scale
      (gram p.b p.back.b) (1/2^167))
    (hz : Near ((Rotor.layout 26).times j) s (slab s.n L') scale
      (bundle fun t => p.sheet.s.crossingDir p.b (T t).x) (1/2^159))
    (hw : Near ((Rotor.layout 0).times i) s (slab s.n R') scale
      (bundle fun t => p.sheet.t.crossingDir p.a (T t).xᵀ) (1/2^159)) :
    Near s s (net c d e s.n) scale (p.sheet.middle T) (1/2^77) := by
  have hl' := hl.pair_near (p := i) (q := j) (r := Rotor.layout 26)
    (by decide) (by decide) (by decide) ha h.heat hz
  have hr' := hr.pair_near (p := j) (q := i) (r := Rotor.layout 0)
    (by decide) (by decide) (by decide) hb h.heat.exchange hw
  have hv := h.vac.mult 4
  rw [Int.cast_ofNat] at hv
  exact ((hl'.add hr').sub hv).widen (by norm_num)

end Setting
end
end Theory.KitaevCut.Inset.Machine.Iron
