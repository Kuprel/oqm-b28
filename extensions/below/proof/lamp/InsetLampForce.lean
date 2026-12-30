import InsetLampJoint

/-!
# Combining the two error bounds

The actual load is a root contribution F times the opposite ports
plus the child contribution C. The field Z includes the multiplier
for the restriction to low rows.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3200
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal.Lamp
open Ends Ends.Basis Ends.Line Matrix Board Minor
open Guard (Rows)
noncomputable section
variable {I J H N : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype N]
    {a : Frame I} {r : Frame J} {p : Frame H} {s : Frame N}
    {l : Basis H} {f : Basis J} {w : Lamp} {b : Block} {u v : Storage} {pay : Rows}
    [DecidableEq H] [DecidableEq J]

def demand (l : Basis H) (P F : Matrix H J ℝ) :=
  (1-l.initial*l.read)ᵀ * P - (1/2:ℝ) • F

def railCost (R : Matrix I H ℝ) (M : Matrix I (Extra J) ℝ) (C : Matrix H (Extra J) ℝ) :=
  (1/2:ℝ) • C - Rᵀ*M

theorem balance (l : Basis H) (f : Basis J) (R : Matrix I H ℝ)
    (P F : Matrix H J ℝ) (M : Matrix I (Extra J) ℝ) (E V C : Matrix H (Extra J) ℝ) :
    station l f R P M (F * f.ports.root + C) E =
      (E - V) + discrepancy l f P (demand l P F) V (railCost R M C) := by
  rw [station,backMap,discrepancy,demand,railCost,forkPair,Matrix.sub_mul,
    Matrix.smul_mul,smul_add]
  abel

structure Describes (w : Lamp) (b : Block) (a : Frame I) (r : Frame J) (p : Frame H)
    (s : Frame N) (l : Basis H) (f : Basis J) (R : Matrix I H ℝ)
    (F : N → Matrix H J ℝ) (C : N → Matrix H (Extra J) ℝ) : Prop where
  signs : w.tags p r l f
  root : Near (p.times r) s (slab s.n w.p) scale
    (bundle fun t => demand l ((w.picked b a r p s).P t) (F t)) (1/2^124)
  offset : Near (p.times r.extra) s (w.offset a.n r.n s.n) scale
    (bundle fun t => railCost R ((w.picked b a r p s).M t) (C t)) (1/2^96)

theorem Checked.force (g : w.Checked b u v pay p.n a.n r.n s.n)
    (gb : b.Checked p.n (width r.n) s.n)
    (hp : p.n ≤ 512) (hm : 0 < r.n) (hr : r.n ≤ 40)
    (hl : Near p p.extra (u.root p.n) scale l.ports.root Storage.tiny)
    (hv : Near r r.extra (v.root r.n) scale f.ports.root Storage.fine)
    {R : Matrix I H ℝ} {F : N → Matrix H J ℝ} {C : N → Matrix H (Extra J) ℝ}
    (hg : w.Describes b a r p s l f R F C)
    {D : Matrix H H ℝ} {Q : Matrix (Extra J) (Extra J) ℝ}
    (hy : Box (bundle ((w.picked b a r p s).response D Q) - bundle (b.target p r.extra s))
      (1/2^90)) :
    precise l.tag (extraTag f) ((w.picked b a r p s).error l f R D Q
      (fun t => F t * f.ports.root + C t)) := by
  intro t i j he
  rw [Trial.error,balance _ _ _ _ _ _ _ (b.target p r.extra s t),Matrix.add_apply]
  exact (abs_add_le ..).trans ((add_le_add (hy (i,j) t)
    (g.disc gb hp hm hr hl hv hg.root hg.offset hg.signs t i j he)).trans (by norm_num))

end
end Theory.KitaevCut.Inset.Machine.Iron.Metal.Lamp
