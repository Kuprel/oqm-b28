import DriftPin

/-!
# Turning a relative energy drop into a loss in the endpoint counts
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Drift
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Splice Descent
open scoped Real

variable {u : Vec n} {d : ℝ}

theorem singles_nonnegative (hu : ∀ i, 0 ≤ u i) : 0 ≤ singleSum u := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [single_step]
    exact add_nonneg (ih (fun i => hu (Sum.inl i))) (hu (Sum.inr _))

theorem large_signed (ht : 0 < t) (hu : Good (D t n) u s)
    (hK : 0 ≤ K) (hr : 0 < r) (hw : 8 ≤ r*√((n:ℝ)+1))
    (h : response t u + 2*K*Descent.cost t u ≤ -2*r) :
    2 ≤ s := by
  have hn : 0 ≤ Descent.cost t u := div_nonneg (dot_self_nonneg _) (by positivity)
  have he : response t u ≤ -2*r := by linarith only [h,mul_nonneg hK hn]
  have h1 : r^2 ≤ Descent.cost t u := by
    nlinarith only [response_sq hu.unit t,he,hr]
  rw [Descent.cost,le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)] at h1
  have h2 := h1.trans (upper_square hu)
  rw [← Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity),← mul_pow] at h2
  have h3 : 8 ≤ |s| + 1 :=
    hw.trans ((sq_le_sq₀ (by positivity) (by positivity)).mp h2)
  have h4 : 0 ≤ odds u := div_nonneg (singles_nonnegative hu.nonneg) (hu.nonneg _)
  have h5 : -1 ≤ s := by
    rw [mode_identity ht hu]
    linarith only [ht,mul_nonneg ht.le h4]
  rcases le_total s 0 with hs|hs
  · rw [abs_of_nonpos hs] at h3
    linarith
  rw [abs_of_nonneg hs] at h3
  linarith

theorem pin_error (hu : u ⬝ᵥ u = 1) :
    -√((n:ℝ)+1) ≤ (L n *ᵥ u) ⬝ᵥ (direction n *ᵥ u) := by
  let w := √((n:ℝ)+1)
  have hw : w^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
  have h1 := direction_norm u
  rw [Theory.KitaevCut.q,hu,mul_one,← hw] at h1
  have h := dot_self_nonneg (direction n *ᵥ u + w • (L n *ᵥ u))
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,h1,
    unit_image (L_symm n) (L_sq n) u,hu,dotProduct_comm (direction n *ᵥ u) (L n *ᵥ u)] at h
  apply (mul_le_mul_iff_right₀ (show 0 < w by unfold w; positivity)).mp
  change w * -w ≤ _
  linarith only [h]

theorem steep (ht : 0 < t) (hu : Good (D t n) u s)
    (hK : 0 ≤ K) (hr : 0 < r) (hw : 8 ≤ r*√((n:ℝ)+1))
    (h : response t u + 2*K*Descent.cost t u ≤ -2*r) :
    2 ≤ s ∧ u ⬝ᵥ (direction n *ᵥ u) < -(K/4)*s := by
  have hs := large_signed ht hu hK hr hw h
  let w := √((n:ℝ)+1)
  have hw' : w^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hw₀ : 0 < w := by unfold w; positivity
  have hh : w < r*((n:ℝ)+1) := by
    rw [← hw']
    change 8 ≤ r*w at hw
    nlinarith only [mul_le_mul_of_nonneg_right hw hw₀.le,hw₀]
  have hb : s^2/4 ≤ Theory.KitaevCut.q (arm t n) u :=
    le_trans (by nlinarith only [hs]) (lower_square hu (by linarith))
  rw [response,Descent.cost] at h
  have hn : 0 < (n:ℝ)+1 := by positivity
  field_simp at h
  have h1 : (arm t n *ᵥ u) ⬝ᵥ (direction n *ᵥ u) =
      s*(u ⬝ᵥ (direction n *ᵥ u)) + (L n *ᵥ u) ⬝ᵥ (direction n *ᵥ u) := by
    rw [arm,add_mulVec,hu.eig,add_dotProduct,smul_dotProduct,smul_eq_mul]
  refine ⟨hs,?_⟩
  apply (mul_lt_mul_iff_of_pos_left (show 0 < s by linarith)).mp
  linarith only [h,h1,pin_error hu.unit,hh,mul_le_mul_of_nonneg_left hb hK]

end
end Theory.KitaevCut.Drift
