import InsetMistProducts

/-!
# Pairing each central correction with the auxiliary response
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

namespace Wing.Checked
variable {w : Wing} {G H Z : Rows}
    (h : w.Checked p.n r.n q.n s.n G H Z) 
    {D : Matrix I K ℝ} {V : N → Matrix I J ℝ} {W : N → Matrix K J ℝ}

include h in
theorem trans_near (hg : Near p r (slab r.n G) scale D (1/2^167)) :
    Near r p (slab p.n w.A) scale Dᵀ (1/2^167) :=
  hg.turn.copy (by change radius + radius < radix; decide) h.transpose

include h in
theorem out_near (hp : p.n ≤ 40) (hq : 0 < q.n)
    (hg : Near p r (slab r.n G) scale D (1/2^167))
    (hc : Near (p.times q) s (slab s.n H) scale (bundle V) (1/2^150)) :
    Near (r.times q) s (slab s.n w.X) scale (bundle fun t => Dᵀ * V t) (1/2^118) := by
  have ht := h.trans_near hg
  apply (ht.liftRows hc (hp.trans (by decide)) hq ht.raw_box hc.raw_box h.out).widen
  exact (add_le_add_left (error_order hp (by positivity) (by positivity)
    (by positivity) (by positivity)) _).trans (by norm_num [error,residue])

include h in
theorem pair_near (hp : p.n ≤ 40) (hq : 0 < q.n) (hm : r.n*q.n ≤ 5000)
    (hg : Near p r (slab r.n G) scale D (1/2^167))
    (hc : Near (p.times q) s (slab s.n H) scale (bundle V) (1/2^150))
    (hz : Near (r.times q) s (slab s.n Z) scale (bundle W) (1/2^159)) :
    Near s s (slab s.n w.D) scale (paired (fun t => Dᵀ * V t) W) (1/2^79) := by
  have he := h.out_near hp hq hg hc
  apply (he.round_pair hz (hm.trans (by decide)) h.pair).widen
  exact (add_le_add_left (error_order hm (by positivity) (by positivity)
    (by positivity) (by positivity)) _).trans (by norm_num [error,residue])

end Wing.Checked

end
end Theory.KitaevCut.Inset.Machine.Iron
