import PairDecayWalk

/-!
# Reading the determinant on the singleton and vacuum coordinates
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PairDecay
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {θ : ℝ}
open scoped Real
open Polynomial
variable {u : Vec n}
variable {M : ℝ}

theorem combine (x y : Colors n) (α β : ℂ) (t θ : ℝ)
    (he : ∀ i, ‖α * val t θ (x i) - β * val t θ (y i)‖ ≤ M * u i) :
    ‖α * val t θ (oneSite x) - β * val t θ (oneSite y)‖ ≤ M * singleSum u := by
  induction n with
  | zero =>
    change ‖α * val t θ 0 - β * val t θ 0‖ ≤ M * 0
    simp
  | succ n ih =>
    change ‖α * val t θ (oneSite (x ∘ Sum.inl) + x (Sum.inr (vac n))) -
          β * val t θ (oneSite (y ∘ Sum.inl) + y (Sum.inr (vac n)))‖ ≤ _
    rw [map_add,map_add,mul_add,mul_add,add_sub_add_comm,single_step,mul_add]
    exact (norm_add_le _ _).trans (add_le_add
      (ih (u:=kept u) _ _ fun i => he (Sum.inl i)) (he (Sum.inr (vac n))))

theorem unscale {x : ℂ} {g : ℝ} (hg : 0 < g)
    (h : ‖(g:ℂ)⁻¹^(2*k) * x‖ ≤ M) : ‖x‖ ≤ M*g^(2*k) := by
  rw [norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg hg.le,
    inv_pow,inv_mul_eq_div] at h
  exact (div_le_iff₀ (pow_pos hg _)).mp h

theorem difference (ht : 0 < t) (h : Area u M (paths n t θ k) (labelled n t θ k)) :
    ‖val t θ (chosenEmpty n k) - val t θ (chosenSingle n k)‖ ≤
      (M*u (vac n)*singleSum u)*(growth n t)^(2*k) := by
  let g := (growth n t:ℂ)⁻¹
  have hw := combine (u:=u) (M:=M*u (vac n)) (half n k) (pick n k)
    (g^(2*k)*val t θ (pick n k (vac n))) (g^(2*k)*val t θ (half n k (vac n))) t θ
    (fun i => by
      have he := h i (vac n)
      simp only [cross,paths,labelled,normalized] at he
      rw [show M*u (vac n)*u i = M*u i*u (vac n) by ring]
      convert he using 2
      unfold g
      rw [mul_comm 2 k,pow_mul]
      ring)
  apply unscale (growth_pos ht n)
  rw [chosenEmpty,chosenSingle,map_mul,map_mul]
  unfold g at hw
  convert hw using 2
  ring

theorem pairs (ht : 0 < t) (h : Dom u M (paths n t θ k)) :
    ‖val t θ (bothStarts n k)‖ ≤ (M^2*u (vac n)*singleSum u)*(growth n t)^(2*k) := by
  let g := (growth n t:ℂ)⁻¹
  have hw := combine (u:=u) (M:=M^2*u (vac n)) (half n k) (half n k)
    (g^(2*k)*val t θ (half n k (vac n))) 0 t θ
    (fun i => by
      have he := mul_le_mul (h (vac n)) (h i) (norm_nonneg _)
        ((norm_nonneg _).trans (h (vac n)))
      rw [← norm_mul] at he
      simp only [paths,normalized] at he
      rw [zero_mul,sub_zero,show M^2*u (vac n)*u i = M*u (vac n)*(M*u i) by ring]
      convert he using 2
      unfold g
      rw [mul_comm 2 k,pow_mul]
      ring)
  apply unscale (growth_pos ht n)
  rw [bothStarts,map_mul]
  unfold g at hw
  convert hw using 2
  ring

end
end Theory.KitaevCut.PairDecay
