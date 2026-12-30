import InsetSpurPad

/-!
# Accuracy of the short products before the rows are placed in the larger frame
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

namespace Spur
variable {N : Type} [Fintype N] {s : Frame N} {m : ℕ} {a : Spur} {x : Arch}
    {d : Relay} {X : Rows} {z : Bool → Rows} {T : N → Line.Triple (Fin x.n) (Fin m)}

abbrev point (x : Arch) (m : ℕ) := x.small.times (Frame.ord m)
abbrev level (x : Arch) (m : ℕ) := x.big.times (Frame.ord m)
abbrev lastLevel (x : Arch) (m : ℕ) := x.aux.times (Frame.ord m)
abbrev smallNear (x : Arch) (m : ℕ) (s : Frame N) (A : Rows)
    (W : N → Matrix (Fin x.n) (Fin m) ℝ) (v : ℝ) :=
  Near (point x m) s (slab s.n A) scale (bundle W) v

structure Parts (a : Spur) (x : Arch) (m : ℕ) (s : Frame N)
    (T : N → Line.Triple (Fin x.n) (Fin m)) : Prop where
  weight : smallNear x m s a.Y (fun t => x.model.Y * (T t).x) (1/2^188)
  coeff : smallNear x m s a.TV (fun t => x.model.T * (x.model.side.coeff * (T t).x)) (1/2^140)
  extra : smallNear x m s a.Z
    (fun t => (Low.withZ x.a.s x.z).weighted x.n * (T t).x) (1/2^188)
  vac : smallNear x m s a.E (fun t => x.model.side.vac * (T t).x) (1/2^188)
  edge : ∀ b, smallNear x m s (a.edge b) (fun t => x.model.Y * (T t).z b) (1/2^188)
  step : ∀ b, smallNear x m s (a.step b) (fun t => x.model.side.vac * (T t).z b) (1/2^188)

theorem low_product {A B : Rows} {Y : Matrix (Fin x.n) (Fin x.n) ℝ}
    {W : N → Matrix (Fin x.n) (Fin m) ℝ}
    (hx : Near x.small x.small (slab x.n A) scale Y 0)
    (hw : smallNear x m s X W (1/2^223)) (hn : x.n ≤ 40) (hm : 0 < m)
    (h : ∀ i < x.n*m, liftRows x.n m s.n A X B i = true) :
    smallNear x m s B (fun t => Y * W t) (1/2^188) := by
  apply (hx.liftRows hw (hn.trans (by decide)) hm hx.raw_box hw.raw_box h).widen
  exact (add_le_add_left (error_order hn (by norm_num) (by positivity)
    (by positivity) (by positivity)) _).trans (by norm_num [error,residue])

theorem Checked.parts (g : a.Checked x m s.n d X z) (h : x.Ready) (hm : 0 < m)
    (hw : smallNear x m s X (fun t => (T t).x) (1/2^223))
    (hz : ∀ b, smallNear x m s (z b) (fun t => (T t).z b) (1/2^223)) :
    a.Parts x m s T := by
  refine ⟨low_product h.low.weight hw h.short hm g.one,?_,
    low_product h.Z hw h.short hm g.extra,low_product h.E hw h.short hm g.vac,?_,?_⟩
  · have ht : Box ((slab s.n X).mat (point x m) s scale) 16 :=
      (clipped_box (p := point x m) (q := s) g.small (by decide) (by decide)).weaken
        (by norm_num [scale])
    have hu := h.TV.liftRows hw (h.short.trans (by decide)) hm h.TV.raw_box ht g.coeff
    simp only [Matrix.mul_assoc] at hu
    apply hu.widen
    exact (add_le_add_left (error_order h.short (by positivity) (by positivity)
      (by positivity) (by norm_num)) _).trans (by norm_num [error,residue])
  · rintro (_|_)
    · exact low_product h.low.weight (hz false) h.short hm g.left
    · exact low_product h.low.weight (hz true) h.short hm g.right
  · rintro (_|_)
    · exact low_product h.E (hz false) h.short hm g.head
    · exact low_product h.E (hz true) h.short hm g.tail

end Spur
end
end Theory.KitaevCut.Inset.Machine.Iron
