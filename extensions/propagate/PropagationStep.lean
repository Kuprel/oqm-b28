import PropagationCost

/-!
# Propagating a small boundary response

A single, freely chosen positive scale suffices at each step.
Dividing by the local field makes the estimate uniform even as
the first coefficient tends to zero.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Propagation
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {u : Cube n → ℝ}

def response (t r s : ℝ) (u : Cube n → ℝ) (i : ℕ) :=
  s * (u ⬝ᵥ (bit n i *ᵥ u)) / field t r i

theorem response_nonneg (ht : 0 < t) (hr : 0 < r) (hs : 0 ≤ s)
    (hu : Good (charge t r n) u s) (i : ℕ) : 0 ≤ response t r s u i :=
  div_nonneg (mul_nonneg hs (dotProduct_nonneg_of_nonneg (show 0 ≤ u from hu.nonneg)
    (bit_pos (show 0 ≤ u from hu.nonneg) i))) (field_pos ht hr _).le

theorem pushes (ht : 0 < t) (hr : 0 ≤ r) (hu : Good (charge t r n) u s)
    (hi : i < m) (hm : m < n) :
    (2*field t r i) • (bit n (i+1) *ᵥ u) ≤
    rest t r n m (-(s^2)) *ᵥ (bit n i *ᵥ u) := by
  have hu' : 0 ≤ u := hu.nonneg
  have q : ((2*field t r i) • edge n i) *ᵥ u ≤ strip t r n m *ᵥ u :=
    fun x => dotProduct_le_dotProduct_of_nonneg_right (strip_lower ht hr hi hm x) hu'
  rw [rest_bit ht hu hi hm]
  have h : bit n i *ᵥ (((2*field t r i) • edge n i) *ᵥ u) ≤
      bit n i *ᵥ (strip t r n m *ᵥ u) :=
    fun x => dotProduct_le_dotProduct_of_nonneg_left q (bit_nonneg _ _ x)
  rwa [smul_mulVec,mulVec_smul,mulVec_mulVec,bit_edge] at h

theorem rescale {b c x y d h : ℝ} (hb : 0 < b) (ht : 0 < t) (hs : 0 ≤ s)
    (hd : s*d ≤ c)
    (ha : 2*b*(b*h)*y ≤ 2*b*x + (b*h)^2*d) :
    2*t*h*(s*y/t) ≤ 2*(s*x/b) + h^2*c := by
  field_simp
  apply (mul_le_mul_iff_right₀ hb).mp
  linarith only [mul_le_mul_of_nonneg_left ha hs,
    mul_le_mul_of_nonneg_left hd (sq_nonneg (b*h))]

theorem response_step (ht : 0 < t) (hr : 0 < r) (hrt : r ≤ t)
    (hs : 0 ≤ s) (hu : Good (charge t r n) u s)
    (hi : i+3 < n) (hh : 0 ≤ h) :
    2*t*h*response t r s u (i+1) ≤
      2*response t r s u i + h^2 * allowance t (i+2) := by
  have h1 : i < i+2 := by omega
  have h2 : i+1 < i+2 := by omega
  have hm : i+2 < n := by omega
  have u0 : 0 ≤ u := hu.nonneg
  have h0 : 0 ≤ rest t r n (i+2) (-(s^2)) *ᵥ u := by
    rw [rest_ground hu]
    exact fun x => dotProduct_nonneg_of_nonneg (strip_nn ht hr.le n _ x) u0
  have v0 : 0 ≤ rest t r n (i+2) (-(s^2)) *ᵥ (bit n (i+1) *ᵥ u) := by
    rw [mulVec_mulVec,rest_comm ht _ _ h2 hm,← mulVec_mulVec]
    exact bit_pos h0 _
  have hp := field_pos ht hr i
  have a := contact (rest_tr ht r (-(s^2)) hm) (rest_neg ht hr.le _ hm)
    u0 (bit_pos u0 i) h0 v0 (pushes ht hr.le hu h1 hm)
    (by positivity) (mul_nonneg hp.le hh)
  rw [response,response,show field t r (i+1) = t by simp [field]]
  exact rescale hp ht hs (strip_bound ht hr.le hrt hs hu h2 hi) a

end
end Theory.KitaevCut.Propagation
