import TurnFlowSurge

/-!
# A linear certificate using the positivity of a branch and its reflection
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.TurnFlow
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {u y w : V n} {v : V (n+1)} {K c b : ℝ}


open Turn KinkSquare


def admissible (r : ℝ) (y : V n) : Prop :=
  (∀ z, 0 ≤ y z) ∧ (∀ z, 0 ≤ reversePin r y z) ∧
  ∀ z, |walsh n (r • y) z| ≤ walsh n (reversePin r y) z

theorem valid (hr : 0 < r) (hv : Good (D r (n+1)) v 0) : admissible r (added v) := by
  refine ⟨fun i => hv.nonneg _,?_,?_⟩
  · rw [branch hv]
    exact fun i => mul_nonneg hr.le (hv.nonneg _)
  · intro i
    rw [branch hv,wscale,wscale,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      abs_mul,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (ReflectCut.strict (ReflectCut.pair hr hv).dual i).le hr.le

theorem pair_positive {x y w z : V n}
    (hx : ∀ i, |walsh n y i| ≤ walsh n x i) (hw : ∀ i, |walsh n z i| ≤ walsh n w i) :
    0 ≤ w ⬝ᵥ x + z ⬝ᵥ y := by
  rw [← ReflectCut.iso w x,← ReflectCut.iso z y,dotProduct,dotProduct,← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  have h := mul_le_mul (hw i) (hx i) (abs_nonneg _)
    ((abs_nonneg _).trans (hw i))
  rw [← abs_mul] at h
  linarith only [neg_le_abs (walsh n z i * walsh n y i),h]

def certificate (K r : ℝ) (u : V n) : Prop :=
  ∃ a w z : V n, (∀ i, 0 ≤ a i) ∧ (∀ i, |walsh n z i| ≤ walsh n w i) ∧
    ∀ i, (reversePin r (a+w) + r • z) i ≤
      (T n *ᵥ (direction n *ᵥ u) + (K*((n:ℝ)+1)) • u) i

theorem linear_bound (hr : 0 < r) (hc : certificate K r u)
    (hy : admissible r y) :
    -(K * ((n:ℝ)+1) * (u ⬝ᵥ y)) ≤ (T n *ᵥ (direction n *ᵥ u)) ⬝ᵥ y := by
  obtain ⟨a,w,z,ha,hw,he⟩ := hc
  have h₁ : 0 ≤ a ⬝ᵥ reversePin r y :=
    Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hy.2.1 i)
  have h₂ := pair_positive hy.2.2 hw
  have h₃ : (reversePin r (a+w) + r • z) ⬝ᵥ y ≤
      (T n *ᵥ (direction n *ᵥ u) + (K*((n:ℝ)+1)) • u) ⬝ᵥ y :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (he i) (hy.1 i)
  rw [add_dotProduct,← transpose hr,add_dotProduct,add_dotProduct,smul_dotProduct,
    smul_dotProduct,smul_eq_mul,smul_eq_mul] at h₃
  rw [dotProduct_smul,smul_eq_mul] at h₂
  linarith only [h₁,h₂,h₃]

theorem excluded_by_certificate (hr : 0 < r)
    (hv : Good (D r (n+1)) v 0) (hc : certificate K r u) : ¬ highLoss K u v :=
  (linear_bound hr hc (valid hr hv)).not_gt

theorem point_certificate (h : ∀ i, -(K*((n:ℝ)+1)*u i) ≤ (T n *ᵥ (direction n *ᵥ u)) i) :
    certificate K r u := by
  refine ⟨0,0,0,fun _ => le_rfl,fun i => ?_,fun i => ?_⟩
  · have e := wneg (0 : V n)
    rw [neg_zero] at e
    have hz : walsh n (0 : V n) i = 0 := by
      have he := congrFun e i
      rw [Pi.neg_apply] at he
      linarith only [he]
    rw [hz,abs_zero]
  · simp only [reversePin,zero_add,mulVec_zero,smul_zero,Pi.zero_apply,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
    linarith only [h i]

end
end Theory.KitaevCut.TurnFlow
