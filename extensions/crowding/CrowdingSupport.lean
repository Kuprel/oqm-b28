import CrowdingWindows

/-!
# Supporting lines of the walk eigenvalue
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Crowding
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {u v : Vec n} {x y w d g M : ℝ}

def growth (n : ℕ) (t : ℝ) := lead n t (signed n t)
def mass (u : Vec n) := 1 + u ⬝ᵥ (realOf (ordinary n) *ᵥ u)
def marks (u : Vec n) := u ⬝ᵥ (realOf (PinRow.marked n) *ᵥ u)

theorem growth_pos (ht : 0 < t) (n : ℕ) : 0 < growth n t := by
  obtain ⟨u,hu⟩ := witness n ht
  exact lead_pos ht hu

theorem weight_nonneg (A : Count n) (hu : ∀ i, 0 ≤ u i) (i : Cube n) :
    0 ≤ (realOf A *ᵥ u) i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hu j)

theorem mass_ge (hu : Good (D t n) u s) : 1 ≤ mass u :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hu.nonneg i) (weight_nonneg _ hu.nonneg i))

theorem marks_pos (hn : 0 < n) (ht : 0 < t) (hu : Good (D t n) u s) : 0 < marks u := by
  have hp := hu.pos (site ht n).neg (site ht n).conn
  apply Finset.sum_pos' (fun i _ => mul_nonneg (hu.nonneg i) (weight_nonneg _ hu.nonneg i))
  refine ⟨vac n,mem_univ _,mul_pos (hp _) ?_⟩
  apply Finset.sum_pos' (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hu.nonneg i))
  exact ⟨vac n,mem_univ _,mul_pos (Nat.cast_pos.mpr (marked_pos hn)) (hp _)⟩

theorem affine (t : ℝ) (u : Vec n) :
    1 + u ⬝ᵥ (layer n t *ᵥ u) = mass u + t*marks u := by
  rw [layer,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,
    ← add_assoc,mass,marks]

theorem hit (ht : 0 < t) (hu : Good (D t n) u (signed n t)) :
    mass u + t*marks u = growth n t := by
  rw [← affine,layer_mode ht hu,dotProduct_smul,smul_eq_mul,hu.unit,mul_one]
  rfl

theorem support (ht : 0 < t) (hu : u ⬝ᵥ u = 1) :
    mass u + t*marks u ≤ growth n t := by
  obtain ⟨v,hv⟩ := witness n ht
  have hh := hv.least u
  rw [hu,mul_one,Theory.KitaevCut.q,symm_dot (site ht n).dsym,
    mulVec_mulVec,eq_sub_of_add_eq (scalar_identity ht n),sub_mulVec,smul_mulVec,
    one_mulVec,dotProduct_comm _ u,dotProduct_sub,dotProduct_smul,smul_eq_mul,hu,mul_one] at hh
  rw [← affine,growth,lead,radius]
  linarith only [hh]

theorem marks_order (h : a < b) (ha : 0 < a)
    (hu : Good (D a n) u (signed n a)) (hv : Good (D b n) v (signed n b)) :
    marks u ≤ marks v := by
  have hb := ha.trans h
  have hk := support ha hv.unit
  have hj := support hb hu.unit
  rw [← hit ha hu] at hk
  rw [← hit hb hv] at hj
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [hk,hj]

theorem growth_mono (hn : 0 < n) (ha : 0 < a) (h : a ≤ b) :
    growth n a ≤ growth n b := by
  obtain ⟨u,hu⟩ := witness n ha
  rw [← hit ha hu]
  exact (add_le_add_right (mul_le_mul_of_nonneg_right h (marks_pos hn ha hu).le) _).trans
    (support (ha.trans_le h) hu.unit)

end
end Theory.KitaevCut.Crowding
