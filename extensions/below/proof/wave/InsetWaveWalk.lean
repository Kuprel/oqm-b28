import InsetRotorReal
import InsetStrictGainShort

/-!
# Exact readings from the short realization

Compute all three series from a single transition product. The
auxiliary vectors in the zero-run equations can be read in the
original coordinates, before the change of basis for the norm estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.Iron.Rotor
open Matrix Guard StrictRun Coef Ends
noncomputable section

abbrev S := Fin 83
abbrev Vector83 := S → ℝ

def path (v : StrictGain.Short) : Word → Matrix S S ℝ
  | [] => 1
  | d :: w => v.s.trans 83 d * path v w

def value (v : StrictGain.Short) := v.s.W 83 (v.weight 83)

variable {v : StrictGain.Short} {D : Proposal}

theorem path_append (v : StrictGain.Short) (w : Word) (d : Bool) :
    path v (w ++ [d]) = path v w * v.s.trans 83 d := by
  induction w with
  | nil => simp [path]
  | cons t w h => simp only [List.cons_append,path,h,Matrix.mul_assoc]

theorem result_on (h : Accepted v.s 83 D) (e : ℝ) (z : Space 83)
    (b : Column (Space 83)) (w : Word) :
    (actual h e).read z b w =
      (position h z ᵥ* path v w) ⬝ᵥ functional h b := by
  induction w generalizing z with
  | nil => rw [Machine.Model.read_nil,path,Matrix.vecMul_one,apply_column h]
  | cons d w ih =>
    change (actual h e).read ((actual h e).T d z) b w = _
    rw [ih,transition,path,Matrix.vecMul_vecMul]

theorem end_eq (h : Accepted v.s 83 D) (e : ℝ) :
    functional h (actual h e).b = v.s.v 83 :=
  funext (basis_output h e)

theorem actual_stable (h : Accepted v.s 83 D) (e : ℝ) :
    (actual h e).Stable 1.0125 := by
  have ht : (actual h e).Contraction 1.0125 := (h.stable e _ _).contract
  obtain ⟨_,_,hb,hc⟩ := ht
  exact Machine.Model.stable hb hc

theorem value_eq (h : Accepted v.s 83 D) (hv : v.Valid 83) (w : Word) :
    value v w = (v.s.u 83 ᵥ* path v w) ⬝ᵥ v.s.v 83 := by
  unfold value
  rw [← h.eq_series,Machine.Model.W,result_on (v := v),StrictRun.start,hv.head,end_eq (v := v)]

theorem back_eq (h : Accepted v.s 83 D) (hv : v.Valid 83) (w : Word) :
    run back (value v) w =
      (v.s.u 83 ᵥ* path v w) ⬝ᵥ Q h (v.weight 83) := by
  unfold value
  rw [← h.eq_series,Machine.Model.right_sum (by norm_num) (actual_stable (v := v) h _) (h.ends _),
    result_on (v := v),StrictRun.start,hv.head]
  rfl

theorem front_eq (h : Accepted v.s 83 D) (w : Word) :
    leftRun (value v) w = (StrictRun.P h (v.weight 83) ᵥ* path v w) ⬝ᵥ v.s.v 83 := by
  unfold value
  rw [← h.eq_series,Machine.Model.left_sum (by norm_num) (actual_stable (v := v) h _) (h.ends _),
    result_on (v := v),end_eq (v := v)]
  rfl

end
end Theory.KitaevCut.Inset.Machine.Iron.Rotor
