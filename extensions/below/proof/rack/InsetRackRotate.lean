import InsetRackSelect

/-!
# The two signed children on the first two low blocks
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
open Ends.Basis KitaevCheck
variable {w : Lamp} {x y : Arch} {X : Rows} {z : Bool → Rows} {A : Board}
    {n : ℕ} {N : Type} [Fintype N] {s : Frame N}
    {T : N → Line.Triple (Fin x.n) (Fin y.n)}

namespace Rack
variable {a : Rack} {G : Rows} {V : N → Matrix (Fin x.n) (Fin y.n) ℝ}
    (h : a.Checked x y s.n G) (hx : x.Ready) (hy : y.Ready)
    (hm : 0 < y.n)
    (hg : Near (Spur.point x y.n) s (slab s.n G) scale (bundle V) (1/2^149))

theorem turn_step {B : Rows} (k : Bool) (hw : x.Ready)
    (hs : ∀ i < x.n, checkTurn x.n (x.c.A k) B i = true) :
    Near x.small x.small (slab x.n B) scale (x.model.a.trans k)ᵀ (1/2^223) ∧
    Box ((slab x.n B).mat x.small x.small scale) 64 := by
  refine ⟨(hw.low.trans k).turn.copy (by change radius+radius < radix; decide) hs,?_⟩
  simp only [checkTurn,copyRow,Bool.and_eq_true] at hs
  exact (clipped_box (p := x.small) (q := x.small) (fun i hi => (hs i hi).1)
    (by decide) (by decide)).weaken (by norm_num [scale])

def branch (x y : Arch) (V : Matrix (Fin x.n) (Fin y.n) ℝ) (k : Bool) :=
  Line.marked x.model.a V * y.model.a.trans (!k)

include h hy hm hg in
theorem Checked.rotated (k : Bool) :
    Spur.smallNear x y.n s (a.X k) (fun t => branch x y (V t) k) (1/2^134) := by
  have hb : ∀ i < y.n, checkTurn y.n (y.c.A (!k)) (a.B (!k)) i = true := by
    cases k
    · exact h.last
    · exact h.first
  have hr : ∀ i < x.n*y.n, a.rotate y s.n k i = true := by
    cases k
    · exact h.left
    · exact h.right
  obtain ⟨ht,hc⟩ := turn_step (!k) hy hb
  have hh := (hg.tint x.model.a x.a.s.odd (fun _ => rfl)).copy
    (by change radius+radius < radix; decide) h.mark
  have he := ht.spinRows hh (hy.short.trans (by decide)) hm hc hh.raw_box hr
  rw [transpose_transpose] at he
  exact he.widen ((add_le_add_left (error_order hy.short (by norm_num) (by norm_num)
    (by positivity) (by norm_num)) _).trans (by norm_num [error,residue]))

include h hx hy hm hg in
theorem Checked.moved (k : Bool) :
    Spur.smallNear x y.n s (a.Y k)
      (fun t => (x.model.a.trans false)ᵀ * branch x y (V t) k) (1/2^120) := by
  have he := h.rotated hy hm hg k
  have hr : ∀ i < x.n*y.n, a.next x y s.n k i = true := by
    cases k
    · exact h.head
    · exact h.tail
  obtain ⟨ht,hc⟩ := turn_step false hx h.low
  apply (ht.liftRows he (hx.short.trans (by decide)) hm hc he.raw_box hr).widen
  exact (add_le_add_left (error_order hx.short (by norm_num) (by norm_num)
    (by norm_num) (by positivity)) _).trans (by norm_num [error,residue])

include h hx hy hm hg in
theorem Checked.exposed (k : Bool) :
    Near (Spur.level x y.n) s (a.entry x y s.n k) scale
      (bundle fun t => x.model.side.stripᵀ * branch x y (V t) k) (1/2^119) := by
  have ht := (h.rotated hy hm hg k).put_lift (x.small.loc_low x.aux x.a.left) (by norm_num)
  have hb := (h.moved hx hy hm hg k).put_lift (x.small.loc_ap x.aux x.a.left false) (by norm_num)
  have he := ht.sub hb
  erw [Lamp.bundle_sub] at he
  simp only [SideData.strip,transpose_sub,transpose_mul,Matrix.sub_mul,Matrix.mul_assoc]
  exact he.widen (by norm_num)

end Rack
end
end Theory.KitaevCut.Inset.Machine.Iron
