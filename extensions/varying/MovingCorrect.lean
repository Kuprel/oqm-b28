import MovingArc

/-!
# Continuity of both real corrections to the leading projection
-/

set_option autoImplicit false
set_option maxHeartbeats 540000
namespace Theory.KitaevCut.Moving
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

def quadTerm (n : ℕ) (t : ℝ) :=
  second (PairDecay.plain n t) (ink n t) (projector n t) (slope n t)
    (density n t) (curvature n t)

theorem ink_cont (hn : 0 < n) (ht : 0 < t) : ContinuousAt (ink n) t :=
  ((growth_cont hn ht).inv₀ (growth_pos ht n).ne').smul
    (continuousAt_id.smul continuousAt_const)

theorem inverse_cont (hn : 0 < n) (ht : 0 < t) :
    ContinuousAt (fun x => (Saddle.shift (PairDecay.plain n x) (projector n x))⁻¹) t := by
  have h : ContinuousAt (fun x => Saddle.shift (PairDecay.plain n x) (projector n x)) t :=
    (continuousAt_const.sub (plain_cont hn ht)).add (proj_cont hn ht)
  let A := fun x => Saddle.shift (PairDecay.plain n x) (projector n x)
  have hi : ContinuousAt Inv.inv (A t) := inv_continuous (mode_shift ht n)
  have hh := hi.tendsto.comp (show Tendsto A (𝓝 t) (𝓝 (A t)) from h)
  exact hh

theorem slope_cont (hn : 0 < n) (ht : 0 < t) : ContinuousAt (slope n) t :=
  (inverse_cont hn ht).mul (((ink_cont hn ht).mul (proj_cont hn ht)).sub
    ((density_cont hn ht).smul (proj_cont hn ht)))

theorem curvature_cont (hn : 0 < n) (ht : 0 < t) : ContinuousAt (curvature n) t := by
  have hc : Continuous (fun y : Vec n × Mat n => y.1 ⬝ᵥ y.2 *ᵥ y.1) :=
    continuous_fst.dotProduct (continuous_snd.matrix_mulVec continuous_fst)
  let A := fun x => (mode n x,ink n x * slope n x)
  have hA : ContinuousAt A t :=
    (mode_cont hn ht).prodMk ((ink_cont hn ht).mul (slope_cont hn ht))
  have hh := (hc.tendsto (A t)).comp hA.tendsto
  exact hh

theorem quad_cont (hn : 0 < n) (ht : 0 < t) : ContinuousAt (quadTerm n) t :=
  (inverse_cont hn ht).mul ((((ink_cont hn ht).mul (slope_cont hn ht)).sub
    ((density_cont hn ht).smul (slope_cont hn ht))).sub
      ((curvature_cont hn ht).smul (proj_cont hn ht)))

theorem correction (ht : 0 < t) (n : ℕ) :
    Jet (castC (PairDecay.plain n t)) (castC (ink n t)) (castC (projector n t))
      (castC (slope n t)) (castC (quadTerm n t)) (density n t) (curvature n t) :=
  jet_eq (u:=mode n t) rfl (Drift.fixed ht (mode_good ht n)) (right_fixed ht n)
    (idem ht n) (mode_shift ht n) rfl rfl rfl rfl

end
end Theory.KitaevCut.Moving
