import InsetWaveWalk
import InsetRealDerivative

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.Iron.Rotor
open Matrix Guard StrictRun Coef Ends
noncomputable section


open Galerkin Transfer
variable {n : ℕ} {u : Series}

theorem remove_add_one (d : Bool) (f g u : Series) (k : ℕ) :
    remove d k (f + g) u = remove d k f u + remove d k g u := by
  induction k generalizing f g u with
  | zero => simp only [Transfer.remove,Pi.add_apply,add_smul]
  | succ k ih => simp only [Transfer.remove,tailAt_add,ih];abel

theorem remove_scale_one (d : Bool) (s : ℝ) (f u : Series) (k : ℕ) :
    remove d k (s • f) u = s • remove d k f u := by
  induction k generalizing f u with
  | zero => simp only [Transfer.remove,Pi.smul_apply,smul_eq_mul,smul_smul]
  | succ k ih => simp only [Transfer.remove,tailAt_smul,ih,smul_add]

theorem peel_add_one (hu : Stops n u) (d : Bool) (f g : Series) :
    peel d (f + g) u = peel d f u + peel d g u := by
  funext w
  simp only [peel,remove_add_one,Pi.add_apply]
  exact (hu.sum_peel d f w).tsum_add (hu.sum_peel d g w)

theorem peel_scale_one (d : Bool) (s : ℝ) (f u : Series) :
    peel d (s • f) u = s • peel d f u := by
  funext w
  simp only [peel,remove_scale_one,Pi.smul_apply,smul_eq_mul,tsum_mul_left]

def stripMap (d : Bool) (hu : Stops n u) : Series →ₗ[ℝ] Series where
  toFun f := peel d f u
  map_add' := peel_add_one hu d
  map_smul' := fun c f => peel_scale_one d c f u

theorem peel_total {I : Type} [Fintype I] (hu : Stops n u) (d : Bool) (f : I → Series) :
    peel d (∑ i, f i) u = ∑ i, peel d (f i) u :=
  map_sum (stripMap d hu) f _

end
end Theory.KitaevCut.Inset.Machine.Iron.Rotor
