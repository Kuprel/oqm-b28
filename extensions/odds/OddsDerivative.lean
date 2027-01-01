import MovingTest

/-!
# The mark density from the signed ground equation
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Odds
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band Moving
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

variable {u : Vec n}

theorem compare (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    |signed n a| ≤ |signed n b| + Turn.weight n * |b-a| := by
  have hu := mode_good hb n
  have h1 := parabola ha hu
  have h2 := direction_bound hu.unit
  have h3 := neg_le_abs ((b-a)*signed n b*(mode n b ⬝ᵥ (direction n *ᵥ mode n b)))
  rw [abs_mul,abs_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg (b-a))
    (abs_nonneg (signed n b)))
  have hw := weight_pos n
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [add_sq,sq_abs,mul_pow,weight_sq,sq_abs]
  linarith only [h1,h3,h4]

theorem mean_cost (ha : 0 < a) (hu : u ⬝ᵥ u = 1) :
    Theory.KitaevCut.q (D a n) u = 1+level n a - (Crowding.mass u + a*marks u) := by
  rw [Theory.KitaevCut.q,symm_dot (site ha n).dsym,
    mulVec_mulVec,eq_sub_of_add_eq (scalar_identity ha n),sub_mulVec,smul_mulVec,
    one_mulVec,dotProduct_comm _ u,dotProduct_sub,dotProduct_smul,smul_eq_mul,hu,mul_one,
    ← Crowding.affine]
  ring

theorem linear (ht : 0 < t) (hu : Good (D t n) u (signed n t)) :
    marks u = 2*((n:ℝ)+1)*(2+t)-6-2*signed n t*(u ⬝ᵥ (direction n *ᵥ u)) := by
  have hh := direction_norm u
  rw [hu.unit,mul_one,Theory.KitaevCut.q] at hh
  have he := mean_cost (show 0 < t+1 by positivity) hu.unit
  rw [Theory.KitaevCut.q,Localization.affine (t+1) t,add_mulVec,hu.eig,smul_mulVec] at he
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,hu.unit,hh,
    dotProduct_comm (direction n *ᵥ u) u] at he
  have hp := hit ht hu
  rw [growth,lead,radius,Zoom.scalar] at hp
  rw [Zoom.scalar] at he
  linarith only [he,hp]

theorem growth_eq (n : ℕ) (t : ℝ) :
    growth n t = ((n:ℝ)+1)*(2+t)^2-(2+6*t)-(signed n t)^2 := by
  rw [growth,lead,radius,Zoom.scalar]
  ring

end
end Theory.KitaevCut.Odds
