import PairDecayMatrices

/-!
# Complex evaluation of walks with a distinguished forward mark
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PairDecay
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {θ : ℝ}
open scoped Real
open Polynomial
variable {u : Vec n}

def point (t θ : ℝ) := (t:ℂ)*ray θ
def val (t θ : ℝ) : ℕ[X] →+* ℂ := eval₂RingHom (Nat.castRingHom ℂ) (point t θ)

theorem at_X (t θ : ℝ) : val t θ Polynomial.X = point t θ := eval₂_X _ _
theorem at_C (t θ : ℝ) (a : ℕ) : val t θ (C a) = (a:ℂ) :=
  eval₂_C (Nat.castRingHom ℂ) _

def normalized (n k : ℕ) (t θ : ℝ) (x : Colors n) : CVec n := fun i =>
  (growth n t:ℂ)⁻¹^k * val t θ (x i)

def paths (n : ℕ) (t θ : ℝ) (k : ℕ) := normalized n k t θ (half n k)
def labelled (n : ℕ) (t θ : ℝ) (k : ℕ) := normalized n k t θ (pick n k)

theorem apply_phase (x : Colors n) (t θ : ℝ) (k : ℕ) (i : Cube n) :
    (phase n t θ *ᵥ normalized n k t θ x) i =
      (growth n t:ℂ)⁻¹^(k+1) * val t θ
        (times (natural n) x i + Polynomial.X * times (PinRow.marked n) x i) := by
  simp only [Matrix.mulVec,dotProduct,phase,mix,bare,weighted,normalized,times,
    map_add,map_mul,map_sum,at_X,at_C,point,Finset.mul_sum,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_inv,pow_succ,mul_add,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem apply_select (x : Colors n) (t θ : ℝ) (k : ℕ) (i : Cube n) :
    (select n t θ *ᵥ normalized n k t θ x) i =
      (growth n t:ℂ)⁻¹^(k+1) * val t θ
        (2 * Polynomial.X * times (copies n) x i) := by
  simp only [Matrix.mulVec,dotProduct,select,normalized,times,map_mul,map_sum,
    map_ofNat,at_X,at_C,point,Finset.mul_sum,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_inv,Complex.ofReal_ofNat,pow_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem paths_step (n : ℕ) (t θ : ℝ) (k : ℕ) :
    paths n t θ (k+1) = phase n t θ *ᵥ paths n t θ k := by
  funext i
  unfold paths
  rw [apply_phase]
  simp only [normalized,half]

theorem labelled_step (n : ℕ) (t θ : ℝ) (k : ℕ) :
    labelled n t θ (k+1) =
      phase n t θ *ᵥ labelled n t θ k + select n t θ *ᵥ paths n t θ k := by
  funext i
  unfold paths labelled
  rw [Pi.add_apply,apply_phase,apply_select,← mul_add,← map_add]
  simp only [normalized,pick]

end
end Theory.KitaevCut.PairDecay
