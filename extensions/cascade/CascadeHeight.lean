import DriftInteger

/-!
# Clipping the squared minimum of the signed cut
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cascade
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {u v : Vec n} {x y w d g M : ℝ}

theorem choice (n : ℕ) (t : ℝ) : ∃ s : ℝ, 0 < t → ∃ u : Vec n, Good (D t n) u s := by
  by_cases ht : 0 < t
  · have h := site ht n
    obtain ⟨u,s,hu⟩ := exists_good h.dsym h.neg h.conn
    exact ⟨s,fun _ => ⟨u,hu⟩⟩
  · exact ⟨0,fun he => (ht he).elim⟩

def signed (n : ℕ) (t : ℝ) := Classical.choose (choice n t)

theorem witness (n : ℕ) (ht : 0 < t) : ∃ u : Vec n, Good (D t n) u (signed n t) :=
  Classical.choose_spec (choice n t) ht

def height (n : ℕ) (z t : ℝ) := Real.log (max z ((signed n t)^2))

theorem direction_bound (hu : u ⬝ᵥ u = 1) :
    |u ⬝ᵥ (direction n *ᵥ u)| ≤ weight n := by
  have b : (u ⬝ᵥ (direction n *ᵥ u))^2 ≤ (u ⬝ᵥ u) * Theory.KitaevCut.q (direction n) u := by
    simpa only [Theory.KitaevCut.q,dotProduct,pow_two] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (direction n *ᵥ u)
  rw [direction_norm,hu,mul_one,one_mul,← weight_sq] at b
  exact (sq_le_sq.mp b).trans_eq (abs_of_pos (weight_pos n))

theorem parabola (ha : 0 < a) (hu : Good (D b n) u s) :
    (signed n a)^2 ≤ s^2 - 2*(b-a)*s*(u ⬝ᵥ (direction n *ᵥ u)) + ((n:ℝ)+1)*(b-a)^2 := by
  obtain ⟨v,hv⟩ := witness n ha
  have hm := hv.least u
  have hh := direction_norm u
  rw [hu.unit,mul_one,Theory.KitaevCut.q] at hh
  rw [hu.unit,mul_one,Theory.KitaevCut.q,affine a b,add_mulVec,hu.eig,smul_mulVec] at hm
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,hu.unit,hh,
    dotProduct_comm (direction n *ᵥ u) u] at hm
  linarith only [hm]

theorem low_bound (ht : 0 < t) (hu : Good (D t n) u s) : -1 ≤ s := by
  have h : 0 ≤ odds u := div_nonneg (singles_nonnegative hu.nonneg) (hu.nonneg _)
  rw [mode_identity ht hu]
  linarith only [ht,mul_nonneg ht.le h]

theorem endpoint (ht : 0 < t) (hb : bulk t = 0) (n : ℕ) : |signed n t| ≤ 2 := by
  obtain ⟨u,hu⟩ := witness n ht
  obtain ⟨v,s,hv⟩ := Splice.exists_arm ht n
  have hl := Splice.strict ht hb hv
  have hs : s ≤ 1 := by nlinarith only [hl]
  linarith only [near_root ht hu hv,hs]

end
end Theory.KitaevCut.Cascade
