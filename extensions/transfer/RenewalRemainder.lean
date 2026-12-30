import RenewalFixed

/-!
# The derivative away from the unbounded charge

The remainder of the derivative is formed from single shifts,
projections, zero runs and multiplication by fixed series. It has
a finite first moment at every radius above one at which the
starting series has some margin of convergence.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Transfer
open Galerkin
noncomputable section

variable {p s r : ℝ} {W : Series}

theorem linear_remainder (e : ℝ) (hr : 1 < r) (V : Series) :
    LinearOn r (remainder e V) := by
  intro u v a hu hv
  rw [show u-a • v = u + (-a) • v by module]
  simp only [remainder, derivG_add e V (hu.decay hr) ((hv.smul (-a)).decay hr),
    derivG_smul,plus,charge_add,toggle_add,charge_smul,toggle_smul]
  module

theorem base_control (e : ℝ) (hp : 1 < p) :
    Control p (fun u => base e u - plus e u) := by
  have h : (fun u => base e u - plus e u) =
      fun u => stripRight (rightRun e u) - (2:ℝ) • (u ⋆ᵣ y) - e • tailAt true (leftRun u) := by
    funext u
    unfold base
    abel
  rw [h]
  have h0 : 0 ≤ p := by linarith
  have hl := (Control.last hp).comp (Control.back hp e)
  have hm := ((Control.ident p).right h0 (bit p true)).smul 2
  have hr := ((Control.tail hp).comp (Control.front hp)).smul e
  exact (hl.sub hm h0).sub hr h0

theorem bil_left_control (e : ℝ) (hp : 1 < p) (hs : p < s) (hw : Weighted s W) :
    Control p (fun u => bil e W u) := by
  have h0 : 0 ≤ p := by linarith
  have hw' := (Control.ident s).known hp hs hw
  have ht := (Control.back (hp.trans hs) e).known hp hs hw
  have y' := bit p true
  have h1 := (((Control.front hp).left h0 y').left h0 hw').smul e
  have h2 := ((Control.ident p).left h0 y').left h0 ht
  have h3 := ((((Control.ident p).left h0 (bit p false)).left h0 y').left h0 hw').smul 2
  exact (h1.sub h2 h0).sub h3 h0

theorem bil_right_control (e : ℝ) (hp : 1 < p) (hs : p < s) (hw : Weighted s W) :
    Control p (fun u => bil e u W) := by
  have h0 : 0 ≤ p := by linarith
  have hw' := (Control.ident s).known hp hs hw
  have ht := (Control.front (hp.trans hs)).known hp hs hw
  have y' := bit p true
  have h1 := (((Control.ident p).right h0 y').right h0 ht).smul e
  have h2 := ((Control.back hp e).right h0 y').right h0 hw'
  have h3 := ((((Control.ident p).right h0 y').right h0 (bit p false)).right h0 hw').smul 2
  simpa only [bil,assoc,y,x] using (h1.sub h2 h0).sub h3 h0

theorem remainder_control (e : ℝ) (hp : 1 < p) (hs : p < s) (hw : Weighted s W) :
    Control p (remainder e W) := by
  have h0 : 0 ≤ p := by linarith
  have h : remainder e W =
      fun u => base e u-plus e u+bil e W u+bil e u W := by
    funext u
    unfold remainder derivG
    abel
  rw [h]
  exact ((base_control e hp).add (bil_left_control e hp hs hw) h0).add
    (bil_right_control e hp hs hw) h0

theorem first_moment (e : ℝ) (hr : 1 < r) (hs : r < s) (hw : Weighted s W) :
    ∃ D, Moment r D (remainder e W) :=
  moment_between hr hs (fun _ hp hg => remainder_control e hp hg hw) (linear_remainder e hr W)

end
end Theory.KitaevCut.Renewal.Transfer
