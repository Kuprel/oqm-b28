import ResetTest

/-!
# Norm bound from a positive eigenvector
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Reset
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

variable {u : Vec n} {P : Table n}

theorem quadratic_le (hu : ∀ i, 0 < u i) (hp : ∀ i j, 0 ≤ P i j)
    (hs : Pᵀ = P) (he : P *ᵥ u = c • u) (v : Vec n) :
    v ⬝ᵥ (P *ᵥ v) ≤ c * (v ⬝ᵥ v) := by
  let f := fun i j => v i ^ 2 * (P i j * u j) / u i
  have hf : ∑ i, ∑ j, f i j = c * (v ⬝ᵥ v) := by
    unfold dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    rw [← Finset.sum_div,← Finset.mul_sum]
    change v i ^ 2 * (P *ᵥ u) i / u i = _
    rw [he,Pi.smul_apply,smul_eq_mul]
    field_simp [(hu i).ne']
  have hpair (i j : Config n) :
      2 * (v i * (P i j * v j)) ≤ f i j + f j i := by
    have hsym : P j i = P i j := congrFun (congrFun hs i) j
    unfold f
    rw [hsym]
    have hi := hu i
    have hj := hu j
    field_simp
    nlinarith only [mul_nonneg (hp i j) (sq_nonneg (v i * u j - v j * u i))]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hpair i j
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f := fun i j => f j i),hf] at h
  change 2 * (v ⬝ᵥ (P *ᵥ v)) ≤ _ at h
  linarith only [h]

theorem contract (hu : ∀ i, 0 < u i) (hp : ∀ i j, 0 ≤ P i j)
    (hs : Pᵀ = P) (he : P *ᵥ u = c • u) (v : Vec n) :
    (P *ᵥ v) ⬝ᵥ (P *ᵥ v) ≤ c^2 * (v ⬝ᵥ v) := by
  have hp' : ∀ i j, 0 ≤ (P * P) i j :=
    fun i j => Finset.sum_nonneg fun k _ => mul_nonneg (hp i k) (hp k j)
  have hs' : (P * P)ᵀ = P * P := by rw [transpose_mul,hs]
  have he' : (P * P) *ᵥ u = c^2 • u := by
    rw [← mulVec_mulVec,he,mulVec_smul,he,smul_smul,pow_two]
  have h := quadratic_le hu hp' hs' he' v
  rwa [dot_symm hs, mulVec_mulVec]

end
end Theory.KitaevPauli.Ring.Reset
