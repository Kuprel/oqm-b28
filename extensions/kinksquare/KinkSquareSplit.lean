import KinkSquarePin

/-!
# The squared norm of a linear combination with the zero-field operator
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.KinkSquare
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {u v : V n}



def combo (r s : ℝ) (u : V n) : V n := r • u + s • free u

theorem combo_left (r s : ℝ) (x : V (n+1)) :
    lo (combo r s x) = combo r s (lo x) := by
  change r • lo x + s • lo (free x) = _
  rw [free_left]
  rfl

theorem combo_right (r s : ℝ) (x : V (n+1)) :
    hi (combo r s x) = r • hi x + s • pinned (hi x) := by
  change r • hi x + s • hi (free x) = _
  rw [free_right]

theorem core_step (x : V (n+1)) : core x = core (lo x) + weight n (hi x) := by
  rw [core,blocks,vac,core,add_assoc]
  rfl

theorem core_part (r s : ℝ) (x : V n) :
    core (combo r s x) = (r+s)^2 * core x := by
  induction n with
  | zero =>
    rw [core,blocks,core,blocks,vac,combo,free_zero]
    change (r * x () + s * x ())^2 + 0 = _
    ring
  | succ n ih =>
    rw [core_step,core_step,combo_left,combo_right,pin_weight,ih,mul_add]

theorem adjacent_step (x : V (n+1)) :
    blocks adjacent (n+1) x = blocks adjacent n (lo x) + adjacent n (hi x) := rfl

theorem adjacent_part (r s : ℝ) (x : V n) :
    blocks adjacent n (combo r s x) = (r-3*s)^2 * blocks adjacent n x := by
  induction n with
  | zero => rw [blocks,blocks,mul_zero]
  | succ n ih =>
    rw [adjacent_step,adjacent_step,combo_left,combo_right,pin_adjacent,ih,mul_add]

theorem squared (r s : ℝ) (x : V n) :
    combo r s x ⬝ᵥ combo r s x =
      r^2 * (x ⬝ᵥ x) + 2*r*s * base x x + s^2 * (free x ⬝ᵥ free x) := by
  have h : x ⬝ᵥ free x = base x x := dotProduct_neg _ _
  simp only [combo,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm (free x) x,h]
  ring

theorem free_root (hu : Good (D t n) u 0) : free u = t • (direction n *ᵥ u) := by
  have h := kernel hu
  rw [affine t 0,add_mulVec,smul_mulVec,sub_zero] at h
  exact (neg_eq_of_add_eq_zero_right h)

theorem square_root (hu : Good (D t n) u 0) :
    free u ⬝ᵥ free u = ((n:ℝ)+1) * t^2 := by
  have h := direction_norm u
  rw [hu.unit,mul_one,q] at h
  rw [free_root hu,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,h]
  ring

theorem reserve (r s : ℝ) (x : V n) :
    blocks rest n (combo r s x) = r^2 * blocks rest n x +
      2*r*s * blocks distant n x +
      s^2 * (free x ⬝ᵥ free x - core x - 9 * blocks adjacent n x) := by
  have h := Kink.sum (combo r s x)
  rw [squared,core_part,adjacent_part,Kink.sum x,Kink.split] at h
  linarith only [h]

theorem reserve_nonneg (r s : ℝ) (x : V n) :
    0 ≤ r^2 * blocks rest n x + 2*r*s * blocks distant n x +
      s^2 * (free x ⬝ᵥ free x - core x - 9 * blocks adjacent n x) := by
  rw [← reserve]
  exact blocks_nonneg (fun _ _ => rest_nonneg _) _

end
end Theory.KitaevCut.KinkSquare
