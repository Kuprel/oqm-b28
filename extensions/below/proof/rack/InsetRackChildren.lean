import InsetRackRotate

/-!
# The child contribution and the restriction multiplier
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

abbrev ports (x y : Arch) := x.big.times y.small.extra
abbrev Parent (x y : Arch) :=
  Matrix (High x.model.l (Fin x.n) (Rotor.Keys x.m)) (Extra (Fin y.n)) ℝ

theorem as_half (x y : Arch) (M : Matrix (Fin x.n) (Fin y.n) ℝ) :
    (1/2:ℝ) • x.model.side.children y.model.a M =
      forkPair y.model.a (x.model.side.stripᵀ * branch x y M false)
        (x.model.side.stripᵀ * branch x y M true) := by
  simp only [SideData.children,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_smul,
    show (1/2:ℝ)*2 = 1 by norm_num,one_smul,forkPair,branch,Bool.not_false,Bool.not_true]
  rfl

include h hx hy hm hg in
theorem Checked.rail :
    Near (ports x y) s (a.rail x y s.n) scale
      (bundle fun t => (1/2:ℝ) • x.model.side.children y.model.a (V t)) (1/2^119) := by
  have he := fork_near y.model.a (h.exposed hx hy hm hg false) (h.exposed hx hy hm hg true)
    hm (by norm_num)
  simp only [as_half]
  exact he

theorem other (x y : Arch) (s : Frame N) :
    Near (ports x y) s Board.zero scale
      (bundle fun _ => (1/2:ℝ) • (0 : Parent x y)) (1/2^119) := by
  have ht : (bundle fun _ : N => (1/2:ℝ) • (0 : Parent x y)) = 0 := by
    simp only [smul_zero]
    rfl
  erw [ht]
  exact (Near.blank _ _ scale_pos).widen (by norm_num)

end Rack

namespace Links
open Iron.Rack

theorem Checked.offset {C : N → Parent x y}
    {M : N → Matrix (Fin x.n) (Extra (Fin y.n)) ℝ}
    (h : Checked w x y s.n X z A)
    (hn : Near (ports x y) s A scale (bundle fun t => (1/2:ℝ) • C t) (1/2^119))
    (hm : Near (x.small.times y.small.extra) s (slab s.n w.mu) scale (bundle M) 0)
    (hf : Fits (2*x.n*width y.n) s.n (slab s.n w.z)) :
    Near (ports x y) s (w.offset x.n y.n s.n) scale
      (bundle fun t => Lamp.railCost x.model.side.route.low (M t) (C t)) (1/2^96) := by
  have he := hm.put_lift (x.small.loc_low x.aux x.a.left) le_rfl
  have ht := hn.sub he
  erw [Lamp.bundle_sub] at ht
  have hw := ht.snap_to (u := scale) (v := 1) (extend_ok hf _) scale_pos
    (by decide) (by decide : 0 < (2^60:ℕ)) (by decide) h.cap h.rail
  exact hw.widen (by norm_num [scale])

end Links

end
end Theory.KitaevCut.Inset.Machine.Iron
