import TiltedReturnsOrder

/-! A positive eigenvector controls the quadratic form of a symmetric step. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.TiltedReturns
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open Insertions
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}
variable {a b r t : ℝ}

theorem weighted_pair {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a b : ℝ) :
    2*(a*b) ≤ (a*a/p)*q + (b*b/q)*p := by
  field_simp
  linarith only [sq_nonneg (a*q-b*p)]

theorem half_sum (A : Table n) (x p : Config n → ℝ) :
    (∑ u, ∑ v, A u v * ((x u*x u/p u)*p v)) =
      (fun u => x u*x u/p u) ⬝ᵥ A *ᵥ p := by
  simp only [mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

theorem eigen_form (h : Positive A) (he : Aᵀ = A) (p : Config n → ℝ) (hp : ∀ u, 0 < p u)
    (hr : A *ᵥ p = d • p) (x : Config n → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤ d*(x ⬝ᵥ x) := by
  let f := fun u v : Config n => A u v * ((x u*x u/p u)*p v)
  have ht : (∑ u, ∑ v, f u v) = d*(x ⬝ᵥ x) := by
    unfold f
    rw [half_sum,hr,dotProduct,dotProduct,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Pi.smul_apply,smul_eq_mul]
    have hu := hp u
    field_simp
  have hs : 2*(x ⬝ᵥ A *ᵥ x) ≤ (∑ u, ∑ v, f u v) + ∑ u, ∑ v, f u v := by
    conv_rhs => rhs;rw [Finset.sum_comm]
    simp only [mulVec,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    unfold f
    have hm : A v u = A u v := by rw [← transpose_apply A u v,he]
    rw [hm]
    linarith only [mul_le_mul_of_nonneg_left (weighted_pair (hp u) (hp v) (x u) (x v)) (h u v)]
  rw [ht] at hs
  linarith

end
end Theory.KitaevPauli.Ring.TiltedReturns
