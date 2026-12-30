import InsetLampSide

/-!
# Paying the measured defect on each allowed coordinate
-/
set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 3200
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal.Lamp
open Ends Ends.Basis Ends.Line Matrix Board Minor
open Guard (Rows)
noncomputable section
variable {I J H N : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype N]
    {a : Frame I} {r : Frame J} {p : Frame H} {s : Frame N}
    {l : Basis H} {f : Basis J} {w : Lamp} {b : Block} {u v : Storage} {pay : Rows}

theorem on_row {A : Board} {m n i j : ℕ} (hf : Fits m n A)
    (hs : 4*A.cap ≤ radix) (hi : i < m) (hj : j < n) (ht : A.check n (2^344) i = true) :
    |(A.cell i j:ℝ) / ((scale*scale:ℕ):ℝ)| ≤ 1/2^104 := by
  rw [Board.check,hf.packed i hi] at ht
  have hh := tight_ok (r := 2^344) (by decide) (by decide)
    (fun k hk => by have := hf.limit i hi k hk; omega) ht j hj
  have hx : |(A.cell i j:ℝ)| ≤ 2^344 := by exact_mod_cast hh
  rw [abs_div]
  apply le_trans (div_le_div_of_nonneg_right hx (abs_nonneg _))
  norm_num [scale]

variable [DecidableEq H] [DecidableEq J]
variable {S : N → Matrix H J ℝ} {Z : N → Matrix H (Extra J) ℝ}

theorem Checked.disc (g : w.Checked b u v pay p.n a.n r.n s.n)
    (gb : b.Checked p.n (width r.n) s.n)
    (hp : p.n ≤ 512) (hm : 0 < r.n) (hr : r.n ≤ 40)
    (hl : Near p p.extra (u.root p.n) scale l.ports.root Storage.tiny)
    (hv : Near r r.extra (v.root r.n) scale f.ports.root Storage.fine)
    (hs : Near (p.times r) s (slab s.n w.p) scale (bundle S) (1/2^124))
    (hz : Near (p.times r.extra) s (w.offset a.n r.n s.n) scale (bundle Z) (1/2^96))
    (ht : w.tags p r l f)
    (t : N) (i : H) (j : Extra J) (he : l.tag i * extraTag f j = 1) :
    |discrepancy l f ((w.picked b a r p s).P t) (S t) (b.target p r.extra s t) (Z t) i j| ≤
      1/2^91 := by
  have hy := g.linear gb hp hm hr hl hv hs hz
  have hi := (p.times r.extra).bound (i,j)
  have hc := g.joint _ hi
  simp only [Lamp.joint,ht i j he,ite_true] at hc
  have hh := on_row hy.fits (safe_size _ _ _ _ _ _ _ _ hp hr) hi (s.bound t) hc
  have ha := hy.close (i,j) t
  rw [Matrix.sub_apply] at ha
  change |(w.residual b u v p.n a.n r.n s.n).mat (p.times r.extra) s (scale*scale) (i,j) t|
    ≤ 1/2^104 at hh
  have h1 := (abs_add_le ..).trans (add_le_add ha hh)
  rw [sub_add_cancel] at h1
  exact h1.trans (by norm_num)

end
end Theory.KitaevCut.Inset.Machine.Iron.Metal.Lamp
