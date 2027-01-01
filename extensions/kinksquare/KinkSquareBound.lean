import KinkSquareSplit

/-!
# A sharp inequality for the contribution from longer separations
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.KinkSquare
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {u v : V n}



theorem quad {a b c : ℝ} (ha : 0 ≤ a)
    (h : ∀ r s : ℝ, 0 ≤ r^2 * a + 2*r*s * b + s^2 * c) :
    b^2 ≤ a*c := by
  rcases ha.eq_or_lt with he|he
  · by_cases hz : b = 0
    · rw [← he,hz]
      norm_num
    have e := h (-(1+c)/(2*b)) 1
    rw [← he,mul_zero,zero_add,one_pow,one_mul,mul_one,
      mul_comm 2, mul_assoc, div_mul_cancel₀ _ (show 2*b ≠ 0 by positivity)] at e
    linarith
  · have e := h (-b) a
    exact le_of_mul_le_mul_left (by linarith only [e] : a*b^2 ≤ a*(a*c)) he

theorem distant_sq (u : V n) :
    (blocks distant n u)^2 ≤ blocks rest n u *
      (free u ⬝ᵥ free u - core u - 9 * blocks adjacent n u) :=
  quad (blocks_nonneg (fun _ _ => rest_nonneg _) _) (fun r s => reserve_nonneg r s u)

theorem budget (hu : Good (D t n) u 0) :
    core u + 9 * blocks adjacent n u ≤ ((n:ℝ)+1) * t^2 := by
  have h := reserve_nonneg 0 1 u
  rw [square_root hu] at h
  linarith only [h]

theorem longer (hu : Good (D t n) u 0) :
    (blocks distant n u)^2 ≤ (1-core u-blocks adjacent n u) *
      (((n:ℝ)+1)*t^2-core u-9*blocks adjacent n u) := by
  have e : blocks rest n u = 1-core u-blocks adjacent n u := by
    linarith only [Kink.sum u,hu.unit]
  have h := distant_sq u
  rw [square_root hu,e] at h
  exact h

theorem deficit {k a b d : ℝ} (h : b^2 ≤ (1-k-a)*(d-k-9*a))
    (ha : 0 ≤ k-3*a) (hb : k-3*a ≤ -b) :
    k+9*a-16*k*a ≤ d*(1-k-a) := by
  have he : (k-3*a)^2 ≤ (-b)^2 := pow_le_pow_left₀ ha hb 2
  linarith only [h,he]

theorem necessary_at (hu : Good (D t n) u 0)
    (hk : 0 ≤ core u - 3 * blocks adjacent n u)
    (hb : core u - 3 * blocks adjacent n u ≤ -blocks distant n u) :
    core u + 9 * blocks adjacent n u - 16 * core u * blocks adjacent n u ≤
      ((n:ℝ)+1)*t^2 * (1-core u-blocks adjacent n u) :=
  deficit (longer hu) hk hb

theorem strict (ht : 0 < t) (hu : Good (D t n) u 0)
    (hk : 0 ≤ core u - 3 * blocks adjacent n u)
    (hs : ((n:ℝ)+1)*t^2 * (1-core u-blocks adjacent n u) <
      core u + 9 * blocks adjacent n u - 16 * core u * blocks adjacent n u) :
    0 < u ⬝ᵥ (direction n *ᵥ u) := by
  by_contra! h
  have e := mul_nonpos_of_nonneg_of_nonpos ht.le h
  rw [Kink.root ht hu] at e
  exact hs.not_ge (necessary_at hu hk (by linarith only [e]))

end
end Theory.KitaevCut.KinkSquare
