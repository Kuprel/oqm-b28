import InsetBudPull

/-!
# Bounding both the cost and the remaining projection error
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
namespace Bud
open Spur
variable {N : Type} [Fintype N] {s : Frame N} {x y : Arch} {w : Lamp} {a : Spur}
    {d : Relay} {H X : Rows} {z : Bool → Rows}
    {T : N → Line.Triple (Fin x.n) (Fin y.n)}
    {P : N → Matrix (High x.model.l (Fin x.n) (Rotor.Keys x.m)) (Fin y.n) ℝ}

def load (x y : Arch) (c : Line.Triple (Fin x.n) (Fin y.n))
    (V : Matrix (Fin x.n) (Fin y.n) ℝ) :=
  x.model.side.gradient y.model.a y.model.Y (y.u.held y.small) c.x V (direction x c)

variable {V : N → Matrix (Fin x.n) (Fin y.n) ℝ}
    (g : Checked w x y s.n a d H) (h : y.Ready) (hm : 0 < y.n)
    (hv : y.u.Checked y.n) (hs : y.model.Yᵀ = y.model.Y)
    (hf : Near (level x y.n) s (slab s.n a.F) scale
      (bundle fun t => direction x (T t)) (1/2^138))
    (he : Near (point x y.n) s (slab s.n H) scale (bundle V) (1/2^150))
    (hz : Near (lastLevel x y.n) s (slab s.n (d.diff s.n)) scale
      (bundle fun t => x.model.side.crossingDir y.model.a (T t).x) (1/2^159))

include g h hm hv hs hf he hz in
theorem Checked.cost_near :
    Near (level x y.n) s (cost x y s.n a d H) (scale*scale)
      (bundle fun t => load x y (T t) (V t)) (1/2^124) := by
  have ht : Box ((slab y.n y.u.D).mat y.small y.small scale) 256 :=
    (clipped_box (p := y.small) (q := y.small) g.store (by decide) (by decide)).weaken
      (by norm_num [scale])
  have hu := (hv.precise (p := y.small)).right_small hf hm ht hf.raw_box
  rw [hv.sym (p := y.small)] at hu
  have hu' := hu.widen (error_order h.short (by norm_num) le_rfl (by positivity) (by norm_num))
  have hh := (he.put_lift (x.small.loc_front x.aux x.a.left) (by positivity)).promote scale_pos
  have hr := h.low.weight.right_small hz hm h.capY hz.raw_box
  have hy : (y.a.s.weighted y.n)ᵀ = y.a.s.weighted y.n := hs
  rw [hy] at hr
  have hr' := hr.widen (error_order h.short (by norm_num) le_rfl (by positivity) (by norm_num))
  have hg := hr'.put_lift (x.small.loc_rear x.aux x.a.left) (by norm_num [error])
  have hw := (hu'.add hh).add hg
  erw [Lamp.bundle_add,Lamp.bundle_add] at hw
  unfold cost
  rw [spin_eq,spin_eq]
  exact hw.widen (by norm_num [error])

theorem root_loss : (3/2^127:ℝ) + |((1:ℤ):ℝ)/(2:ℕ)| * (1/2^124) +
    ((2^264:ℕ):ℝ)/((scale:ℝ)*((scale*2:ℕ):ℝ)) ≤ 1/2^124 := by norm_num [scale]

theorem one_scale (A : Board) : A.scale 1 = A := by
  cases A
  simp [Board.scale]

theorem project_root {I J : Type} [Fintype I] [DecidableEq I]
    (l : Basis I) (P F : Matrix I J ℝ) :
    (1 - l.initial*l.read)ᵀ * P - (1/2:ℝ) • F = Lamp.demand l P F := rfl

end Bud
end
end Theory.KitaevCut.Inset.Machine.Iron
