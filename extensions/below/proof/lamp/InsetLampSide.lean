import InsetLampLinear

/-!
# An entrywise bound on the visible part of the dual residual
-/
set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 3200
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal.Lamp
open Ends Ends.Basis Ends.Line Matrix Board Minor
open Guard (Rows)
noncomputable section
variable {I J H N : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype N]
    {a : Frame I} {r : Frame J} {p : Frame H} {s : Frame N}
    {l : Basis H} {f : Basis J} {w : Lamp} {b : Block} {u v : Storage} {pay : Rows}

omit [Fintype I] [Fintype J] [Fintype N] in
theorem bundle_add (X Y : N → Matrix I J ℝ) : bundle X + bundle Y = bundle fun t => X t + Y t := by
  ext; rfl

omit [Fintype I] [Fintype J] [Fintype N] in
theorem bundle_sub (X Y : N → Matrix I J ℝ) : bundle X - bundle Y = bundle fun t => X t - Y t := by
  ext; rfl

def tags (w : Lamp) (p : Frame H) (r : Frame J) (l : Basis H) (f : Basis J) :=
  ∀ i j, l.tag i * extraTag f j = 1 → w.live r.n ((p.times r.extra).val (i,j)) = true

def offset (w : Lamp) (l m n : ℕ) := extend (2*l*width m) (slab n w.z)

variable [DecidableEq H] [DecidableEq J]

def discrepancy (l : Basis H) (f : Basis J) (L S : Matrix H J ℝ) (V Z : Matrix H (Extra J) ℝ) :=
  V + Z + forkPair f ((l.trans false)ᵀ*L) ((l.trans true)ᵀ*L) - S*f.ports.root

variable {S : N → Matrix H J ℝ} {Z : N → Matrix H (Extra J) ℝ}

theorem Checked.linear (g : w.Checked b u v pay p.n a.n r.n s.n)
    (gb : b.Checked p.n (width r.n) s.n)
    (hp : p.n ≤ 512) (hm : 0 < r.n) (hr : r.n ≤ 40)
    (hl : Near p p.extra (u.root p.n) scale l.ports.root Storage.tiny)
    (hv : Near r r.extra (v.root r.n) scale f.ports.root Storage.fine)
    (hs : Near (p.times r) s (slab s.n w.p) scale (bundle S) (1/2^124))
    (hz : Near (p.times r.extra) s (w.offset a.n r.n s.n) scale (bundle Z) (1/2^96)) :
    Near (p.times r.extra) s (w.residual b u v p.n a.n r.n s.n) (scale*scale)
      (bundle fun t => discrepancy l f ((w.picked b a r p s).P t) (S t)
        (b.target p r.extra s t) (Z t)) (1/2^92) := by
  have hh : Near (p.times r.extra) s (slab s.n b.H) scale
      (bundle (b.target p r.extra s)) 0 := Near.pure gb.fh scale_pos
  have he := ((rescale (hh.add hz)).add (g.both hp hm hl f)).sub (project hr hv hs)
  rw [bundle_add,bundle_add,bundle_sub] at he
  exact he.widen (by norm_num)

omit [DecidableEq H] [DecidableEq J] in
theorem safe_size (w : Lamp) (b : Block) (u v : Storage) (a h m n : ℕ)
    (hh : h ≤ 512) (hm : m ≤ 40) :
    4*(w.residual b u v h a m n).cap ≤ radix := by
  simp only [residual,full,rest,ports,Board.add,Board.sub,Board.scale,Int.natAbs_natCast,
    slab,raw,extend,fork,front,across,fast,Board.left,Board.right,Board.mix,colsT]
  apply le_trans (b := 4*(scale*(radius+radius) +
    (512*radius*radius+512*radius*radius)+40*radius*radius))
  · gcongr
  · decide

end
end Theory.KitaevCut.Inset.Machine.Iron.Metal.Lamp
