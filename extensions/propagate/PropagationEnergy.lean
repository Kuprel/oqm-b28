import PropagationJoin

/-!
# Bounding block energy by the signed expectation on that block
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Propagation
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {u : Cube (n+1+m) → ℝ}

theorem back_pair (ht : 0 < t) (u : Cube (n+1+m) → ℝ) :
    (front t n m *ᵥ u) ⬝ᵥ (back t n m *ᵥ u) = 0 := by
  have h := congrArg (fun A => u ⬝ᵥ (A *ᵥ u)) (anticommute t n m)
  simp only [add_mulVec,dotProduct_add,← mulVec_mulVec,zero_mulVec,dotProduct_zero] at h
  rw [symm_dot (front_tr ht n m),symm_dot (back_tr ht n m) u,
    dotProduct_comm (back t n m *ᵥ u)] at h
  linarith only [h]

theorem two_unit {v w : Cube n → ℝ} (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (ha : 0 ≤ a) : (v + a • w) ⬝ᵥ (v + a • w) ≤ (1+a)^2 := by
  have h := dot_self_nonneg (v-w)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,hv,hw,dotProduct_comm w v] at h
  rw [add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,
    dotProduct_smul,dotProduct_smul,smul_dotProduct,hv,hw,dotProduct_comm w v]
  simp only [smul_eq_mul]
  linarith only [mul_nonneg ha h]

theorem bridge_norm (ht : 0 < t) (hrt : r ≤ t) (hu : u ⬝ᵥ u = 1) :
    q (bridge n m + (t-r) • T (n+1+m)) u ≤ (1+t-r)^2 := by
  rw [q,add_mulVec,smul_mulVec,add_sub_assoc]
  apply two_unit _ _ (sub_nonneg.mpr hrt)
  · rwa [unit_image (bridge_tr ht n m) (bridge_square ht n m)]
  · rwa [unit_image (site ht _).tsym (site ht _).tsq]

theorem block_bound (ht : 0 < t) (hrt : r ≤ t)
    (hu : Good (charge t r (n+1+m)) u s) :
    total t m ≤ 2*s*(u ⬝ᵥ (front t n m *ᵥ u)) + (1+t-r)^2 := by
  let G := bridge n m + (t-r) • T (n+1+m)
  let v := front t n m *ᵥ u
  have h := congrArg (fun w => v ⬝ᵥ w) hu.eig
  rw [join_charge ht,sub_mulVec,add_mulVec,dotProduct_sub,dotProduct_add,
    dotProduct_smul,smul_eq_mul] at h
  have e : v ⬝ᵥ v - v ⬝ᵥ (G *ᵥ u) = s * (u ⬝ᵥ v) := by
    rw [dotProduct_comm u v]
    have y : v ⬝ᵥ (back t n m *ᵥ u) = 0 := back_pair ht u
    rwa [y,add_zero] at h
  have h1 := dot_self_nonneg (v - G *ᵥ u)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (G *ᵥ u) v] at h1
  have h2 : (G *ᵥ u) ⬝ᵥ (G *ᵥ u) ≤ (1+t-r)^2 := bridge_norm ht hrt hu.unit
  apply (front_lower ht hu.unit).trans
  change v ⬝ᵥ v ≤ 2*s*(u ⬝ᵥ v) + _
  linarith only [e,h1,h2]

end
end Theory.KitaevCut.Propagation
