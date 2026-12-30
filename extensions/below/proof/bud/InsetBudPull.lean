import InsetBudTest

/-!
# Subtracting the projection on the initial state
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

theorem locate (hv : x.a.s.vacuum < x.n) :
    Loc Frame.single x.big x.a.s.vacuum x.model.system.read := by
  have hh := x.small.loc_low x.aux x.a.left
  have h : Loc Frame.single x.small x.a.s.vacuum x.model.a.read := by
    refine ⟨hv,?_⟩
    intro i j
    simp [Frame.single,Frame.ord,Arch.model,Rotor.spec,Shell.Side.basis]
  have hl : x.n ≤ x.big.n := by have hq := hh.room; rw [Nat.zero_add] at hq; exact hq
  refine ⟨le_trans hv hl,?_⟩
  intro i j
  let k : Fin x.n := ⟨_,hv⟩
  change (x.model.a.read * x.R.low) i j = if x.big.val j = x.a.s.vacuum + 0 then 1 else 0
  have ha (v : Fin x.n) : x.model.a.read i v = if k = v then 1 else 0 := by
    rw [h.entry]
    simp [Frame.single,Arch.small,Frame.ord,Fin.ext_iff,k,eq_comm]
  simp [Matrix.mul_apply,ha]
  erw [hh.entry]
  simp [Arch.big,Arch.small,Frame.ord,k]
  rfl

theorem projection {I J : Type} [Fintype I] [DecidableEq I] (l : Basis I) (A : Matrix I J ℝ) :
    A - l.readᵀ * (l.initialᵀ * A) = (1 - l.initial*l.read)ᵀ * A := by
  rw [transpose_sub,transpose_one,transpose_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]

theorem launch (h : x.Ready) (g : a.Checked x y.n s.n d X z) :
    Near Frame.single x.big (slab x.dim a.B) scale x.model.system.initialᵀ (1/2^150) := by
  have hc : (x.start.turn x.dim).cap + radius < radix := by
    change radius + 0 + 0 + radius + 0 + 0 + radius + radius < radix
    decide
  exact h.seed.turn.copy hc g.start

theorem Checked.pull_near (g : Checked w x y s.n a d H) (h : x.Ready)
    (f : a.Checked x y.n s.n d X z) (hv : x.a.s.vacuum < x.n)
    (hn : x.dim ≤ 300) (hm : 0 < y.n)
    (hp : Near (level x y.n) s (slab s.n w.lam) scale (bundle P) 0) :
    Near (level x y.n) s (pull w x y s.n a) (scale*scale)
      (bundle fun t => (1 - x.model.system.initial*x.model.system.read)ᵀ * P t) (1/2^129) := by
  have hb := launch (s := s) h f
  have ht : Box ((slab s.n w.lam).mat (level x y.n) s scale) (2^12) :=
    (clipped_box (p := level x y.n) (q := s) g.amp (by decide) (by decide)).weaken
      (by norm_num [scale])
  have he := hb.left_small hp hm hb.raw_box ht
  have hf := he.widen (b := 1/2^129) ((error_order hn (by positivity) le_rfl
    (by positivity) (by positivity)).trans (by norm_num [error]))
  have hk := (hp.promote scale_pos).sub (hf.put_lift (locate hv) (by norm_num))
  erw [Lamp.bundle_sub] at hk
  rw [zero_add] at hk
  have hh : (fun t => (1 - x.model.system.initial*x.model.system.read)ᵀ * P t) =
      fun t => P t - x.model.system.readᵀ * (x.model.system.initialᵀ * P t) :=
    funext fun t => (projection x.model.system (P t)).symm
  erw [hh]
  unfold pull
  rw [advance_eq]
  exact hk

end Bud
end
end Theory.KitaevCut.Inset.Machine.Iron
