import WalkGapSpan

/-!
# Row sums and quadratic forms for the extra marked choices
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.WalkGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Forward
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

def extra (s : ℝ) (n : ℕ) := kernel s n - kernel 0 n

theorem extra_nonneg (hs : 0 ≤ s) (u v : Config n) : 0 ≤ extra s n u v := by
  rw [extra,Matrix.sub_apply,sub_nonneg,kernel,kernel,of_apply,of_apply]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold idle jump
  split_ifs <;> linarith only [hs]

theorem step_sum (hs : 0 ≤ s) (u : Config n) :
    ∑ v, kernel s n u v ≤ sites n * (1+3*s) := by
  have h : ∑ v, kernel s n u v = (kernel s n *ᵥ fun _ => 1) u := by
    simp [mulVec,dotProduct]
  rw [h,kernel_row]
  calc
    _ ≤ ∑ _ : Fin (n+3), (1+3*s) := by
      refine Finset.sum_le_sum fun j _ => ?_
      unfold idle jump
      split_ifs <;> linarith only [hs]
    _ = _ := by simp [sites]; ring

theorem extra_sum (hs : 0 ≤ s) (u : Config n) :
    ∑ v, extra s n u v ≤ 3*s * sites n := by
  have h : ∑ v, kernel 0 n u v = sites n := by
    simpa [mulVec,dotProduct] using congrFun (kernel_zero n) u
  simp only [extra,Matrix.sub_apply,Finset.sum_sub_distrib,h]
  linarith only [step_sum hs u]

theorem form_bound {ι : Type} [Fintype ι] (P : Matrix ι ι ℝ) (v : ι → ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (ht : Pᵀ = P) (hc : ∀ i, ∑ j, P i j ≤ c) :
    v ⬝ᵥ (P *ᵥ v) ≤ c * (v ⬝ᵥ v) := by
  have h : ∑ i, ∑ j, v i^2 * P i j ≤ c * (v ⬝ᵥ v) := by
    rw [dotProduct,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum,mul_comm,pow_two]
    exact mul_le_mul_of_nonneg_right (hc i) (mul_self_nonneg _)
  have g : ∑ i, ∑ j, 2*(v i * (P i j * v j)) ≤
      ∑ i, ∑ j, (v i^2 * P i j + v j^2 * P j i) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hh : P j i = P i j := congrFun (congrFun ht i) j
    rw [hh]
    linarith only [mul_nonneg (hp i j) (sq_nonneg (v i-v j))]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at g
  rw [Finset.sum_comm (f := fun i j => v j ^ 2 * P j i)] at g
  change 2 * (v ⬝ᵥ (P *ᵥ v)) ≤ _ at g
  simp only [Finset.mul_sum] at g
  linarith only [g,h]

theorem extra_cost (hs : 0 ≤ s) (v : Config n → ℝ) :
    v ⬝ᵥ (kernel s n *ᵥ v) - v ⬝ᵥ (kernel 0 n *ᵥ v) ≤ 3*s * sites n * (v ⬝ᵥ v) := by
  have h := form_bound (extra s n) v (extra_nonneg hs)
    (by rw [extra,transpose_sub,kernel_symm,kernel_symm]) (extra_sum hs)
  rwa [extra,sub_mulVec,dotProduct_sub] at h

end
end Theory.KitaevPauli.Ring.WalkGap
