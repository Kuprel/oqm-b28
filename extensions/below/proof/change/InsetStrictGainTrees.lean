import InsetStrictGainDynamics
import InsetStrictGainMatchLeft
import InsetStrictGainMatchRight

/-!
# The two storage inequalities on the exact coordinate space
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Guard
open scoped Matrix
noncomputable section

variable {d : ℕ} {x : Exact d} {L : Data} {r l : ℝ}

def priceL (S : Rows) (r : ℝ) (v : C d) (h k s : ℝ) :=
  cost S (leading v (h/r) (k/r) s)

def priceR (S : Rows) (r : ℝ) (v : C d) (h s : ℝ) :=
  cost S (pair v (h/r) s)

theorem Certified.emptyL (h : Certified d (d+3) L) (hs : L.start = L.current)
    (r s : ℝ) : priceL L.current r (0 : C d) 0 0 s ≤ 0 := by
  rw [priceL,leading,pair,zero_div,extend_zero,extend_zero,← hs]
  exact h.first s

theorem Certified.emptyR (h : Certified d (d+2) L) (hs : L.start = L.current)
    (r s : ℝ) : priceR L.current r (0 : C d) 0 s ≤ 0 := by
  rw [priceR,pair,zero_div,extend_zero,← hs]
  exact h.first s

theorem Certified.finalL (h : Certified d (d+3) L) (r : ℝ) (v : C d) :
    0 ≤ priceL L.current r v 0 0 0 := by
  rw [priceL,leading,pair,zero_div,cost_extend,cost_extend,cost_extend]
  exact h.clear_cost v

theorem Certified.finalR (h : Certified d (d+2) L) (r : ℝ) (v : C d) :
    0 ≤ priceR L.current r v 0 0 := by
  rw [priceR,pair,zero_div,cost_extend,cost_extend]
  exact h.clear_cost v

theorem Certified.actionL (a : Certified d (d+3) L) (hr : 0 < r)
    (hs : L.start = L.current) (ht : L.stop = L.current)
    (hp : Fits (d+3) L (inDir (d+2) r l) (x.outL r)
      (mirror (x.AL r)) (mirror (x.BL r))) (v : C d) (h k s t z : ℝ) :
    (x.a ⬝ᵥ v - 2*x.mass*h)^2 + r^2 * (
      priceL L.current r (x.T false *ᵥ v) 0 (s-t) t +
      priceL L.current r (x.nextL v h k s t) (s-t) 0 z) -
      priceL L.current r v h k s ≤ l^2*(s-t)^2 := by
  have step := a.step hp (across v (h/r) (k/r) s (r*t) (r*z))
  have inp : signal (inDir (d+2) r l) (across v (h/r) (k/r) s (r*t) (r*z)) =
      l*(s-t) := input_dir (extend (extend v (h/r)) (k/r)) r l s t z hr
  rw [inp,x.output_left v h k s t z hr,x.actionAL v h k s t z hr,x.actionBL v h k s t z hr,
    hs,ht,cost_scale,cost_scale] at step
  unfold across at step
  rw [pair_drop] at step
  unfold priceL
  rw [zero_div]
  linarith only [step]

theorem Certified.actionR (a : Certified d (d+2) L) (hr : 0 < r)
    (f : Bool) (hp : Fits (d+2) L (inDir (d+1) r l) x.outR
      (mirror (x.AR r)) (mirror (x.BR r f))) (v : C d) (h s t z : ℝ) :
    (v ⬝ᵥ x.b)^2 + r^2 * (
      priceR L.start r (v ᵥ* x.T false - (2*h) • x.a) 0 t +
      priceR L.stop r (x.nextR v s t f) (s-t) z) -
      priceR L.current r v h s ≤ l^2*(s-t)^2 := by
  have step := a.step hp (along v (h/r) s (r*t) (r*z))
  have inp : signal (inDir (d+1) r l) (along v (h/r) s (r*t) (r*z)) =
      l*(s-t) := input_dir (extend v (h/r)) r l s t z hr
  rw [inp,x.output_right v h s t z r,x.actionAR v h s t z hr,x.actionBR v h s t z f hr,
    cost_scale,cost_scale] at step
  unfold along at step
  rw [pair_drop] at step
  unfold priceR
  rw [zero_div]
  linarith only [step]

end
end Theory.KitaevCut.Inset.Machine.StrictGain
