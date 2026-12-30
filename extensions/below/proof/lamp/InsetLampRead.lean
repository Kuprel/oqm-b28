import InsetLampFork

/-!
# The exact dyadic multipliers and the comparison with the restriction
-/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal.Lamp
open Ends Ends.Basis Ends.Line Matrix Board Minor
open Guard (Rows)
noncomputable section
variable {I J H N : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype N]
    {a : Frame I} {r : Frame J} {p : Frame H} {s : Frame N}
    {w : Lamp} {b : Block} {u v : Storage} {pay : Rows} {h l m n : ℕ}

theorem Checked.fl (g : w.Checked b u v pay h l m n) :
    Fits (h*m) n (slab n w.lam) := by
  apply fit_slab
  intro i hi
  have ht := g.inputs i hi
  rw [Lamp.inputs,Bool.and_eq_true] at ht
  exact ht.1

theorem Checked.fp (g : w.Checked b u v pay h l m n) :
    Fits (h*m) n (slab n w.p) := by
  apply fit_slab
  intro i hi
  have ht := g.inputs i hi
  rw [Lamp.inputs,Bool.and_eq_true] at ht
  exact ht.2

theorem Checked.fm (g : w.Checked b u v pay h l m n) :
    Fits (l*width m) n (slab n w.mu) := by
  apply fit_slab
  intro i hi
  have ht := g.data i hi
  rw [Lamp.data,Bool.and_eq_true] at ht
  exact ht.1

theorem Checked.fc (g : w.Checked b u v pay h l m n) :
    Fits (l*width m) n (slab n w.c) := by
  apply fit_slab
  intro i hi
  have ht := g.data i hi
  rw [Lamp.data,Bool.and_eq_true] at ht
  exact ht.2

theorem Checked.fz (g : w.Checked b u v pay h l m n) :
    Fits (2*l*width m) n (slab n w.z) := fit_slab g.rail

theorem Checked.fv (g : w.Checked b u v pay h l m n) :
    Fits n n (slab n pay) := by
  apply fit_slab
  intro i hi
  have ht := g.value i hi
  rw [Lamp.value,Bool.and_eq_true] at ht
  exact ht.1

def picked (w : Lamp) (b : Block) (a : Frame I) (r : Frame J) (p : Frame H) (s : Frame N) :
    Trial I J H N where
  W := b.witness p r.extra s
  P := slice ((slab s.n w.lam).mat (p.times r) s scale)
  M := slice ((slab s.n w.mu).mat (a.times r.extra) s scale)

theorem Checked.major (g : w.Checked b u v pay p.n a.n r.n s.n) :
    Near (p.times r) s (slab s.n w.lam) scale (bundle (w.picked b a r p s).P) 0 :=
  Near.pure g.fl scale_pos

theorem Checked.minor (g : w.Checked b u v pay p.n a.n r.n s.n) :
    Near (a.times r.extra) s (slab s.n w.mu) scale (bundle (w.picked b a r p s).M) 0 :=
  Near.pure g.fm scale_pos

theorem Checked.pairing (g : w.Checked b u v pay p.n a.n r.n s.n)
    (ha : a.n ≤ 40) (hr : r.n ≤ 40)
    {C : N → Matrix I (Extra J) ℝ}
    (hc : Near (a.times r.extra) s (slab s.n w.c) scale (bundle C) (1/2^223)) :
    Near s s (slab s.n pay) scale (paired (w.picked b a r p s).M C) (1/2^185) := by
  have hw : width r.n ≤ 81 := by unfold width; omega
  have hm : (a.times r.extra).n ≤ 4096 := le_trans (Nat.mul_le_mul ha hw) (by decide)
  have ht (i : ℕ) (hi : i < s.n) := g.value i hi
  simp only [Lamp.value,Bool.and_eq_true,loss_eq] at ht
  apply ((g.minor.tmul hc).trim g.fv (room (le_trans hm (by decide)))
    (fun i hi => (ht i hi).2)).widen
  rw [cap_value,cap_value]
  have hv : ((a.times r.extra).n:ℝ) ≤ 4096 := by exact_mod_cast hm
  norm_num [error,residue]
  linarith only [hv]

end
end Theory.KitaevCut.Inset.Machine.Iron.Metal.Lamp
