import InsetLampRead

/-!
# Errors in the linear stationarity terms

The high transitions act on a freely chosen dyadic multiplier.
For the other product there is also a small error in the input.
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 3200
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal.Lamp
open Ends Ends.Basis Ends.Line Matrix Board Minor
open Guard (Rows)
noncomputable section
variable {I J H N : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype N]
    {a : Frame I} {r : Frame J} {p : Frame H} {s : Frame N}
    {l : Basis H} {f : Basis J} {w : Lamp} {b : Block} {u v : Storage} {pay : Rows}

theorem Checked.trans [DecidableEq H] (g : w.Checked b u v pay p.n a.n r.n s.n)
    (hp : p.n ≤ 512) (hm : 0 < r.n)
    (hl : Near p p.extra (u.root p.n) scale l.ports.root Storage.tiny) (d : Bool) :
    Near (p.times r) s (front p.n r.n s.n (if d then 1+p.n else 1) u.P w.lam)
      (scale*scale) (bundle fun t => (l.trans d)ᵀ * (w.picked b a r p s).P t) (1/2^110) := by
  rw [front_eq]
  apply ((cols_step hl d).left g.major hm).widen
  have ht : (p.n:ℝ) ≤ 512 := by exact_mod_cast hp
  rw [cap_value]
  norm_num [error,Storage.tiny]
  linarith only [ht]

theorem Checked.both [DecidableEq H] [DecidableEq J] (g : w.Checked b u v pay p.n a.n r.n s.n)
    (hp : p.n ≤ 512) (hm : 0 < r.n)
    (hl : Near p p.extra (u.root p.n) scale l.ports.root Storage.tiny) (f : Basis J) :
    Near (p.times r.extra) s (w.ports u p.n r.n s.n)
      (scale*scale) (bundle fun t => forkPair f
        ((l.trans false)ᵀ * (w.picked b a r p s).P t)
        ((l.trans true)ᵀ * (w.picked b a r p s).P t)) (1/2^110) :=
  fork_near f (g.trans hp hm hl false) (g.trans hp hm hl true) hm (by positivity)

theorem project_error {k : ℕ} (hk : k ≤ 40) :
    error k (1/2^124) Storage.fine (2^24) (2^24) ≤ 1/2^93 := by
  have ht : (k:ℝ) ≤ 40 := by exact_mod_cast hk
  apply le_trans (b := error 40 (1/2^124) Storage.fine (2^24) (2^24))
  · unfold error Storage.fine
    gcongr
  · norm_num [error,Storage.fine]

theorem project_cost (k n : ℕ) (x y : Rows) (hk : k ≤ 40) :
    error k (1/2^124) Storage.fine (limit (slab n y) scale)
      (limit (colsT k 0 (slab (width k) x)) scale) ≤ 1/2^93 := by
  have he : limit (colsT k 0 (slab (width k) x)) scale = limit (slab (width k) x) scale :=
    by unfold limit; rfl
  rw [he,cap_value,cap_value]
  exact project_error hk

theorem project_aux {S : N → Matrix H J ℝ} {X : Matrix J (Extra J) ℝ}
    {x y : Rows} (hm : r.n ≤ 40)
    (hv : Near r r.extra (slab (width r.n) x) scale X Storage.fine)
    (hs : Near (p.times r) s (slab s.n y) scale (bundle S) (1/2^124)) :
    Near (p.times r.extra) s
      (Board.right r.n r.extra.n (colsT r.n 0 (slab (width r.n) x)) (slab s.n y))
      (scale*scale) (bundle fun t => S t * X) (1/2^93) := by
  have ho : 0 < r.extra.n := show 0 < 1+2*r.n by omega
  have hg := ((cols_trans hv).right hs ho).widen (project_cost r.n s.n x y hm)
  rwa [transpose_transpose] at hg

theorem project [DecidableEq J] {S : N → Matrix H J ℝ}
    (hm : r.n ≤ 40) (hv : Near r r.extra (v.root r.n) scale f.ports.root Storage.fine)
    (hs : Near (p.times r) s (slab s.n w.p) scale (bundle S) (1/2^124)) :
    Near (p.times r.extra) s (across r.n s.n v.P w.p)
      (scale*scale) (bundle fun t => S t * f.ports.root) (1/2^93) := by
  rw [across_eq,← show r.extra.n = width r.n from rfl]
  exact project_aux hm hv hs

theorem rescale {A : Board} {e : ℝ} {X : Matrix I J ℝ} (h : Near a r A scale X e) :
    Near a r (A.scale scale) (scale*scale) X e := by
  refine ⟨h.fits.scale_by _,Nat.mul_pos scale_pos scale_pos,?_⟩
  rw [recover]
  exact h.close

end
end Theory.KitaevCut.Inset.Machine.Iron.Metal.Lamp
