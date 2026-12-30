import InsetBeamCross
import InsetLampForce

/-!
# Bounds for individual responses

The Lyapunov matrix is used with every coordinate vector as initial
state. One bound on its diagonal therefore controls all entries of
the two inverse matrices, independently of the chosen initial series.
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace Theory.KitaevCut.Inset.Ends.Line
open Galerkin Transfer Matrix Machine.Iron Machine.Minor
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {a : Basis I} {b : Basis J} {r : ℝ} {P : Matrix I I ℝ}

structure Strong (a : Basis I) : Prop where
  stable : a.Stable
  bound : ∀ (left : Bool) (i j : I), AtMost 1 128 (a.response left i j)

theorem response_store (a : Basis I) (i : I) (hp : P.PosSemidef)
    (hr : 1 < r)
    (h : (P - 1 - r^2 • (pull (a.trans false) P + pull (a.trans true) P)).PosSemidef) :
    Machine.Storage a.move 1 (fun x => x i ()) (box P 1) := by
  refine ⟨fun x => box_nn hp Matrix.PosSemidef.one x,?_⟩
  intro x
  have hz := box_nn h (Matrix.PosSemidef.one (n := Unit)) x
  rw [box_sub_left,box_sub_left,box_scalar_left,box_add_left,mono_pull,mono_pull] at hz
  have ht := add_nonneg
    (box_nn hp Matrix.PosSemidef.one (a.trans false * x))
    (box_nn hp Matrix.PosSemidef.one (a.trans true * x))
  have he := mul_nonneg (show 0 ≤ r^2 - 1 by nlinarith) ht
  simp only [Machine.push,Basis.move]
  linarith only [he,hz,unit_output x i]

theorem strong_of_energy (a : Basis I) (hp : P.PosSemidef) (hr : 1 < r)
    (h : (P - 1 - r^2 • (pull (a.trans false) P + pull (a.trans true) P)).PosSemidef)
    (hdiag : ∀ i, P i i ≤ (128:ℝ)^2) : Strong a := by
  refine ⟨⟨r,P,hr,hp,h⟩,?_⟩
  intro left i j
  let c := {a with initial := Matrix.of (fun k _ => if j = k then 1 else 0)}
  have hc : box P (1 : Matrix Unit Unit ℝ) c.initial ≤ 128^2 := by
    rw [box_linear,Matrix.mul_one]
    simpa [innerM,Matrix.mul_apply,c] using hdiag j
  have hv := (response_store c i hp hr h).output (by norm_num : (0:ℝ) ≤ 128) hc
  have he : Machine.series c.move (fun x => x i ()) c.initial = c.col true i := by
    funext w
    simp [Machine.series,c.walk,Basis.col,Basis.order]
  have hk (w : Word) : c.run w = a.advance w * c.initial := by
    induction w with
    | nil => simp [Basis.run,Basis.advance]
    | cons d w ih => rw [Basis.run,Basis.advance,ih,Matrix.mul_assoc]
  have hi : c.col true i = a.response true i j := by
    funext w
    rw [Basis.col,hk,Basis.response,Matrix.mul_apply]
    simp [c]
  rw [he,hi] at hv
  cases left
  · have hf : a.response false i j = reflected (a.response true i j) := by
      funext w
      simp [Basis.response,Basis.order,reflected]
    rw [hf]
    exact hv.reflected
  · exact hv

theorem Strong.same (ha : Strong a) (hb : Strong b) : Box (sameInverse a b) (2^14) := by
  intro x y
  exact (pair_abs (ha.bound false x.1 y.1) (hb.bound false x.2 y.2)).trans (by norm_num)

theorem Strong.mixed (ha : Strong a) (hb : Strong b) : Box (mixedInverse a b) (2^14) := by
  intro x y
  exact (pair_abs (ha.bound true y.1 x.1) (hb.bound false x.2 y.2)).trans (by norm_num)

end
end Theory.KitaevCut.Inset.Ends.Line
