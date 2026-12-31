import LinearLocal

/-!
# An upper bound on the propagated sum of single flips
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.LinearPass
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Reach
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {x y u : Vec n}

def mass (t : ℝ) (k : ℕ) (x : Vec n) :=
  (steps t n k ⬝ᵥ spread x) / scale n t ^ k

theorem mass_zero (hu : Good (D t n) u 0) :
    t * mass t 0 u = u (vac n) := by
  rw [mass,steps,pow_zero,pow_zero,one_mulVec,div_one,PinRow.empty,
    single_dotProduct,one_mul,spread_root hu]

theorem mass_scaled (ht : 0 < t) (x : Vec n) (k : ℕ) :
    scale n t ^ k * mass t k x = steps t n k ⬝ᵥ spread x := by
  rw [mass,mul_div_cancel₀ _ (pow_pos (scale_pos ht n) k).ne']

theorem mass_nonneg (ht : 0 < t) (hu : Good (D t n) u 0) (k : ℕ) :
    0 ≤ mass t k u := by
  apply div_nonneg _ (pow_nonneg (scale_pos ht n).le k)
  exact Finset.sum_nonneg (fun i _ => mul_nonneg ((steps_cone ht n k).1 i)
    (spread_pos hu.nonneg i))

theorem left_dot_le (h : x ≤ y) (hu : 0 ≤ u) : u ⬝ᵥ x ≤ u ⬝ᵥ y := by
  rw [dotProduct_comm u x,dotProduct_comm u y]
  exact dot_le_of_point h hu

theorem mass_step (ht : 0 < t) (ht' : t ≤ 1) (hu : Good (D t n) u 0)
    (hK : Bounded u K) (k : ℕ) :
    scale n t * (mass t (k+1) u - mass t k u) ≤ 12*K*mass t k u := by
  have e := left_dot_le (growth ht ht' hu hK) (show 0 ≤ steps t n k from (steps_cone ht n k).1)
  rw [symm_dot (walk_symm ht n),← step_succ,dotProduct_smul,smul_eq_mul,
    ← mass_scaled ht,← mass_scaled ht u k,pow_succ] at e
  rw [← mul_le_mul_iff_right₀ (pow_pos (scale_pos ht n) k)]
  linarith only [e]

theorem drop (ht : 0 < t) (ht' : t ≤ 1) (hu : Good (D t n) u 0)
    (hK : Bounded u K) (k : ℕ) :
    scale n t * (flow t k u - flow t (k+1) u) ≤ 40*K*mass t k u := by
  have e := left_dot_le (spread_drift ht ht' (show 0 ≤ u from hu.nonneg) hK)
    (show 0 ≤ steps t n k from (steps_cone ht n k).1)
  rw [← drift_difference ht hu,dotProduct_smul,smul_eq_mul,← mass_scaled ht] at e
  rw [← mul_le_mul_iff_right₀ (pow_pos (scale_pos ht n) k)]
  linarith only [e]

end
end Theory.KitaevCut.LinearPass
