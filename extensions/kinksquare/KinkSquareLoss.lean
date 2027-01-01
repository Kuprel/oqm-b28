import KinkSquareBound

/-!
# A norm obstruction with no signed quantities on either side
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.KinkSquare
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {u v : V n}



def scale (n : ℕ) (t : ℝ) : ℝ := ((n:ℝ)+1)*t^2

theorem scale_nonneg (n : ℕ) (t : ℝ) : 0 ≤ scale n t := by unfold scale; positivity

theorem lower (r : ℝ) (ht : 0 < t) (hu : Good (D t n) u 0) :
    (r+1)^2 * core u + (r-3)^2 * blocks adjacent n u ≤
      r^2 + 2*r*t * (u ⬝ᵥ (direction n *ᵥ u)) + scale n t := by
  have he := Kink.sum (combo r 1 u)
  have h := blocks_nonneg (f := rest) (fun _ y => rest_nonneg y) (combo r 1 u)
  rw [squared,core_part,adjacent_part,square_root hu,hu.unit,Kink.split,
    ← Kink.root ht hu] at he
  unfold scale
  linarith only [he,h]

theorem family (ht : 0 < t) (hu : Good (D t n) u 0)
    (hw : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) (hr : 0 ≤ r) :
    (r+1)^2 * core u + (r-3)^2 * blocks adjacent n u ≤ r^2 + scale n t := by
  have e := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    hr) ht.le) hw
  exact (lower r ht hu).trans (by linarith only [e])

theorem cap (ht : 0 < t) (hu : Good (D t n) u 0)
    (hw : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) :
    (scale n t+1) * core u ≤ scale n t := by
  have hz := scale_nonneg n t
  have h := family ht hu hw hz
  have e := mul_nonneg (sq_nonneg (scale n t-3))
    (blocks_nonneg (f := adjacent) (fun _ y => adjacent_nonneg y) u)
  apply le_of_mul_le_mul_left _ (show 0 < scale n t+1 by positivity)
  linarith only [h,e]

theorem missing (ht : 0 < t) (hu : Good (D t n) u 0)
    (hw : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) :
    1 / (scale n t+1) ≤ blocks adjacent n u + blocks rest n u := by
  have hz := scale_nonneg n t
  have he : blocks adjacent n u + blocks rest n u = 1 - core u := by
    linarith only [Kink.sum u,hu.unit]
  rw [he,div_le_iff₀ (by positivity : 0 < scale n t+1)]
  linarith only [cap ht hu hw]

theorem average_core (ht : 0 < t) (hu : Good (D t n) u 0) :
    (scale n t+1)^2 * core u + (scale n t-3)^2 * blocks adjacent n u -
      scale n t*(scale n t+1) ≤ 2*scale n t*t * (u ⬝ᵥ (direction n *ᵥ u)) := by
  linarith only [lower (scale n t) ht hu]

end
end Theory.KitaevCut.KinkSquare
