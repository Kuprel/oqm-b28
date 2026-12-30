import InsetStrictGainCost

/-!
# The two weighted updates and their delayed coordinates
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Theory.KitaevCut.Inset.Machine.StrictGain.Exact
open Machine.StrictStorage (eps)
open Finset Matrix
noncomputable section

variable {d : ℕ} (x : Exact d) (v : C d) (h k s t z : ℝ) {r : ℝ}

def nextL : C d := x.T true *ᵥ v + eps • (s • x.b - (s-t) • x.q) -
    (2*h) • x.u - (2*k) • x.b

def nextR (f : Bool) : C d := v ᵥ* x.T true + eps • ((s-t) • x.p - s • x.a) -
    (2*(if f then s-t else 0)) • x.a

theorem matL_eq (r : ℝ) (b : Bool) (i : Fin d) :
    signal (x.matL r b i) v = r*(x.T b *ᵥ v) i := by
  simp only [signal,matL,mulVec,dotProduct,mul_sum]
  apply sum_congr rfl
  intros
  ring

theorem matR_eq (r : ℝ) (b : Bool) (i : Fin d) :
    signal (x.matR r b i) v = r*(v ᵥ* x.T b) i := by
  simp only [signal,matR,vecMul,dotProduct,mul_sum]
  apply sum_congr rfl
  intros
  ring

theorem output_left (hr : 0 < r) :
    signal (x.outL r) (across v (h/r) (k/r) s (r*t) (r*z)) =
      x.a ⬝ᵥ v - 2*x.mass*h := by
  simp only [outL,across,leading,signal_pair,signal_extend]
  rw [dotProduct_comm x.a]
  change v ⬝ᵥ x.a + _ + _ + _ + _ + _ = _
  field_simp
  ring

theorem output_right (r : ℝ) :
    signal x.outR (along v (h/r) s (r*t) (r*z)) = v ⬝ᵥ x.b := by
  simp [outR,along,signal_pair]
  rfl

theorem actionAL (hr : 0 < r) :
    update (mirror (x.AL r)) (across v (h/r) (k/r) s (r*t) (r*z)) =
    r • leading (x.T false *ᵥ v) 0 ((s-t)/r) t := by
  ext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun i => ?_) j) j) i
  all_goals
    simp [update_at,AL,across,leading,pair,extend_last,extend_old,
      signal_nil,signal_extend,matL_eq]
  field_simp
  ring

theorem actionBL (hr : 0 < r) :
    update (mirror (x.BL r)) (across v (h/r) (k/r) s (r*t) (r*z)) =
    r • leading (x.nextL v h k s t) ((s-t)/r) 0 z := by
  ext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun i => ?_) j) j) i
  all_goals
    simp [update_at,BL,across,leading,pair,extend_last,extend_old,
      signal_nil,signal_extend,matL_eq,nextL]
  all_goals field_simp
  all_goals ring

theorem actionAR (hr : 0 < r) :
    update (mirror (x.AR r)) (along v (h/r) s (r*t) (r*z)) =
    r • pair (v ᵥ* x.T false - (2*h) • x.a) 0 t := by
  ext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun i => ?_) j) i
  all_goals
    simp [update_at,AR,along,pair,extend_last,extend_old,
      signal_nil,signal_extend,matR_eq]
  field_simp
  ring

theorem actionBR (f : Bool) (hr : 0 < r) :
    update (mirror (x.BR r f)) (along v (h/r) s (r*t) (r*z)) =
    r • pair (x.nextR v s t f) ((s-t)/r) z := by
  ext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun i => ?_) j) i
  all_goals
    simp [update_at,BR,along,pair,extend_last,extend_old,
      signal_nil,signal_extend,matR_eq,nextR,extra]
  all_goals cases f
  all_goals try simp
  all_goals field_simp
  all_goals ring

end
end Theory.KitaevCut.Inset.Machine.StrictGain.Exact
