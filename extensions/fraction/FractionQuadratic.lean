import FractionFloor

/-!
# Converting a spectral interval to an inequality of three moments
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevPauli.Ring.Fraction
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Terminal
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

variable {ι : Type} [Fintype ι] {P : Matrix ι ι ℝ}

theorem switch (hp : Pᵀ = P) (v w : ι → ℝ) :
    v ⬝ᵥ (P *ᵥ w) = (P *ᵥ v) ⬝ᵥ w := by
  conv_rhs => rw [← hp,mulVec_transpose,← dotProduct_mulVec]

theorem interval_moment (hp : Pᵀ = P)
    (lo : ∀ v, -d * (v ⬝ᵥ v) ≤ v ⬝ᵥ (P *ᵥ v))
    (hi : ∀ v, v ⬝ᵥ (P *ᵥ v) ≤ c * (v ⬝ᵥ v)) (h : 0 < c+d) (v : ι → ℝ) :
    (P *ᵥ v) ⬝ᵥ (P *ᵥ v) ≤ (c-d)*(v ⬝ᵥ (P *ᵥ v)) + c*d*(v ⬝ᵥ v) := by
  have upper := hi (P *ᵥ v + d • v)
  have lower := lo (P *ᵥ v - c • v)
  simp only [mulVec_add,mulVec_sub,mulVec_smul,dotProduct_add,dotProduct_sub,add_dotProduct,
    sub_dotProduct,smul_dotProduct,dotProduct_smul,smul_eq_mul] at upper lower
  rw [switch hp v (P *ᵥ v),dotProduct_comm (P *ᵥ v) v] at upper lower
  apply le_of_mul_le_mul_left _ h
  linarith only [upper,lower]

variable [DecidableEq ι]

theorem total_moment (hp : Pᵀ = P)
    (lo : ∀ v, -d * (v ⬝ᵥ v) ≤ v ⬝ᵥ (P *ᵥ v))
    (hi : ∀ v, v ⬝ᵥ (P *ᵥ v) ≤ c * (v ⬝ᵥ v)) (h : 0 < c+d) (k : ℕ) :
    total (P^(2*k+2)) ≤ (c-d)*total (P^(2*k+1)) + c*d*total (P^(2*k)) := by
  have e : P^(1+k) *ᵥ (fun _ => 1) = P *ᵥ (P^k *ᵥ (fun _ => 1)) := by
    rw [pow_add,pow_one,← mulVec_mulVec]
  rw [show 2*k+2 = (1+k)+(1+k) by omega,show 2*k+1 = k+(1+k) by omega,
    two_mul,pairing hp,pairing hp k (1+k),pairing hp k k,e]
  exact interval_moment hp lo hi h _

end
end Theory.KitaevPauli.Ring.Fraction
