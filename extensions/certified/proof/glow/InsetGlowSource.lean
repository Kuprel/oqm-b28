import InsetGlowCopy

/-!
# Soundness of the mixed input links
-/
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal.Relay
open Board Matrix Minor Ends Ends.Line KitaevCheck
open Guard (Rows)
noncomputable section
variable {I J K N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype N]
    {p : Frame I} {q : Frame J} {r : Frame K} {s : Frame N}
    {a : Basis I} {b : Basis K} {A B : Bool → Rows} {M X : Rows} {d : Relay}

theorem Linked.source {q n : ℕ} (h : d.Linked p.n q r.n n A B M X)
    (g : d.Checked p.n r.n n)
    (hp : p.n ≤ 128) (hr : r.n ≤ 128) (hr' : 0 < r.n)
    (ha : ∀ t, Near p p (slab p.n (A t)) scale (a.trans t) (1/2^218))
    (hb : ∀ t, Near r r (slab r.n (B t)) scale (b.trans t) (1/2^218)) :
    d.Source p r (fun t => (a.trans t)ᵀ) b.trans (1/2^218) := by
  refine ⟨hp,hr,hr',?_,?_⟩
  · intro t
    have hh : ∀ i < p.n, d.copyA p.n A t i = true := by
      cases t; exact h.low; exact h.high
    simp only [copyA,every_eq,decide_eq_true_eq] at hh
    refine ⟨clipped_fit (g.a t),scale_pos,fun i j => ?_⟩
    have hi := (ha t).close j i
    simpa only [Matrix.sub_apply,Board.mat,of_apply,transpose_apply,
      hh _ (p.bound i) _ (p.bound j)] using hi
  · intro t
    have hh : ∀ i < r.n, d.copyB B t i = true := by
      cases t; exact h.left; exact h.right
    simp only [copyB,decide_eq_true_eq] at hh
    exact (hb t).same (clipped_fit (g.b t)) (by change radius+radius < radix; decide)
      fun i hi => by simp only [slab,raw,hh i hi]

theorem Linked.drive_near {D : Matrix I J ℝ} {V : N → Matrix J K ℝ}
    (h : d.Linked p.n q.n r.n s.n A B M X)
    (g : d.Checked p.n r.n s.n) (hq : q.n ≤ 40) (hr : 0 < r.n)
    (hm : Near p q (slab q.n M) scale D (1/2^223))
    (ht : Box ((slab q.n M).mat p q scale) 64)
    (hx : Near (q.times r) s (slab s.n X) scale (bundle V) (1/2^223)) :
    Near (p.times r) s (slab s.n d.F) scale (bundle (fun t => D*V t)) (1/2^202) := by
  have hh := h.drive
  simp only [Relay.drive,advance_eq] at hh
  have hc : Box ((slab s.n X).mat (q.times r) s scale) (2^8) :=
    (clipped_box (p := q.times r) (q := s) h.root (by decide) (by decide)).weaken
      (by norm_num [scale])
  have he := hm.left_small hx hr ht hc
  apply (he.snap_to g.f scale_pos scale_pos (by decide : 0 < 2^234)
    (by decide) (short_cap (hq.trans (by decide))) hh).widen
  exact (add_le_add_left (error_order hq (by positivity) (by positivity)
    (by positivity) (by positivity)) _).trans (by norm_num [error,scale])

variable [DecidableEq I] [DecidableEq K]

theorem Linked.solve {D : Matrix I J ℝ} {V : N → Matrix J K ℝ}
    (h : d.Linked p.n q.n r.n s.n A B M X)
    (g : d.Checked p.n r.n s.n)
    (hp : p.n ≤ 128) (hq : q.n ≤ 40) (hr : r.n ≤ 128) (hr' : 0 < r.n)
    (ha : ∀ t, Near p p (slab p.n (A t)) scale (a.trans t) (1/2^218))
    (hb : ∀ t, Near r r (slab r.n (B t)) scale (b.trans t) (1/2^218))
    (hs : Strong a) (hu : Strong b)
    (hm : Near p q (slab q.n M) scale D (1/2^223))
    (ht : Box ((slab q.n M).mat p q scale) 64)
    (hx : Near (q.times r) s (slab s.n X) scale (bundle V) (1/2^223)) :
    Near (p.times r) s (slab s.n (d.diff s.n)) scale
      (bundle fun t => effect (mixedInverse a b - 1) (D*V t)) (1/2^159) := by
  have hd := h.drive_near g hq hr' hm ht hx
  have hv := g.strict (h.source g hp hr hr' ha hb) hs hu hd
  exact hv.copy (by change radius+radius+radius < radix; decide) h.read

end
end Theory.KitaevCut.Inset.Machine.Iron.Metal.Relay
