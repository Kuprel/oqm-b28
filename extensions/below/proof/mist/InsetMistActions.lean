import InsetMistProducts

/-!
# The central mixed correction and the two immediate products
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6800
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Metal Matrix Board Minor Ends Ends.Line
open Guard (Rows)
noncomputable section
variable {I J K N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype N]
    {p : Frame I} {q : Frame J} {r : Frame K} {s : Frame N}
    {A B C : Rows} {a b x y : ℝ}

namespace Mist.Checked
variable {c : Mist} {R : Relay} {U V X : Rows}
    (h : c.Checked p.n q.n s.n R U V X)
    {Y : Matrix J J ℝ} {Z : Matrix I I ℝ}
    {W : N → Matrix I J ℝ} 
    (hu : Near q q (slab q.n U) scale Y (1/2^223))
    (hc : Box ((slab q.n U).mat q q scale) 4)
    (hq : q.n ≤ 40) (hr : 0 < q.n)

include h hu hc hq hr in
theorem hit_near (hw : Near (p.times q) s (slab s.n (R.diff s.n)) scale
    (bundle W) (1/2^159)) :
    Near (p.times q) s (slab s.n c.H) scale (bundle fun t => W t * Yᵀ) (1/2^150) := by
  apply (hu.spinRows hw (hq.trans (by decide)) hr hc hw.raw_box h.hit).widen
  exact (add_le_add_left (error_order hq (by positivity) (by norm_num)
    (by positivity) (by norm_num)) _).trans (by norm_num [error,residue])

include h hu hc hq hr in
theorem add_near (hw : Near (p.times q) s (slab s.n R.F) scale
    (bundle W) (1/2^202)) :
    Near (p.times q) s (slab s.n c.J) scale (bundle fun t => W t * Yᵀ) (1/2^188) := by
  apply (hu.spinRows hw (hq.trans (by decide)) hr hc hw.raw_box h.add).widen
  exact (add_le_add_left (error_order hq (by positivity) (by norm_num)
    (by positivity) (by norm_num)) _).trans (by norm_num [error,residue])

include h in
theorem combined {D : N → Matrix I J ℝ}
    (hj : Near (p.times q) s (slab s.n c.J) scale (bundle W) (1/2^188))
    (he : Near (p.times q) s (slab s.n c.H) scale (bundle D) (1/2^150)) :
    Near (p.times q) s (slab s.n c.G) scale (bundle fun t => W t + D t) (1/2^149) := by
  have hh := hj.add he
  rw [Lamp.bundle_add] at hh
  exact (hh.copy (by change radius+radius+radius < radix; decide) h.coupled).widen (by norm_num)

include h hr in
theorem selected (hp : p.n ≤ 40) (hv : Near p p (slab p.n V) scale Z 0)
    (hw : Near (p.times q) s (slab s.n X) scale (bundle W) (1/2^223)) :
    Near (p.times q) s (slab s.n c.E) scale (bundle fun t => Z * W t) (1/2^190) := by
  apply (hv.liftRows hw (hp.trans (by decide)) hr hv.raw_box hw.raw_box h.select).widen
  exact (add_le_add_left (error_order hp (by norm_num) (by norm_num)
    (by positivity) (by positivity)) _).trans (by norm_num [error,residue])

include h hu hc hq hr in
theorem pair_near (hp : p.n ≤ 40) (hv : Near p p (slab p.n V) scale Z 0)
    (hw : Near (p.times q) s (slab s.n X) scale (bundle W) (1/2^223)) :
    Near s s (slab s.n c.D) scale (paired (fun t => Z * W t * Yᵀ) W) (1/2^128) := by
  have he := h.selected hr hp hv hw
  have hm : p.n*q.n ≤ 1600 := Nat.mul_le_mul hp hq
  have hm' := (hu.spinRows he (hq.trans (by decide)) hr hc he.raw_box h.row).widen (b := 1/2^179)
    ((add_le_add_left (error_order hq (by positivity) (by norm_num)
      (by positivity) (by norm_num)) _).trans (by norm_num [error,residue]))
  apply (hm'.round_pair hw (hm.trans (by decide)) h.pair).widen
  exact (add_le_add_left (error_order hm (by positivity) (by norm_num)
    (by positivity) (by positivity)) _).trans (by norm_num [error,residue])

end Mist.Checked

end
end Theory.KitaevCut.Inset.Machine.Iron
