import ReturnStrict

/-!
# Even path lengths on a symmetric walk

Splitting the path at any prescribed time gives an inner product.
A split at the midpoint and one displaced by one step give log convexity.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.Endpoint
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}

theorem pairing (h : Pᵀ = P) (k l : ℕ) :
    total (P^(k+l)) = (P^k *ᵥ (fun _ => 1)) ⬝ᵥ (P^l *ᵥ fun _ => 1) := by
  rw [← show (P^k)ᵀ = P^k by rw [transpose_pow,h],mulVec_transpose,
    ← dotProduct_mulVec,mulVec_mulVec,← pow_add]
  simp [total,mulVec,dotProduct]

theorem midpoint (h : Pᵀ = P) (k : ℕ) :
    total (P^(2*k)) = ∑ i, ((P^k *ᵥ fun _ => 1) i)^2 := by
  rw [two_mul,pairing h]
  simp [dotProduct,pow_two]

theorem even_logconvex (h : Pᵀ = P) (k : ℕ) :
    total (P^(2*k+2))^2 ≤ total (P^(2*k))*total (P^(2*k+4)) := by
  rw [show 2*k+2 = k+(k+2) by omega,show 2*k+4 = 2*(k+2) by omega,
    pairing h,midpoint h,midpoint h]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

omit [DecidableEq ι] in
theorem rayleigh {u : ι → ℝ} (hu : ∀ i, 0 < u i) (hp : ∀ i j, 0 ≤ P i j)
    (hs : Pᵀ = P) (he : P *ᵥ u = c • u) (v : ι → ℝ) :
    v ⬝ᵥ (P *ᵥ v) ≤ c * (v ⬝ᵥ v) := by
  let f := fun i j => v i^2 * P i j * u j / u i
  have hf : ∑ i, ∑ j, f i j = c * (v ⬝ᵥ v) := by
    rw [dotProduct,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hh := congrFun he i
    change ∑ j, P i j * u j = c*u i at hh
    simp only [f, mul_assoc,← Finset.sum_div,← Finset.mul_sum,hh]
    have h0 := hu i
    field_simp
  have hpair (i j : ι) : 2 * (v i * (P i j * v j)) ≤ f i j + f j i := by
    have hr : P j i = P i j := congrFun (congrFun hs i) j
    unfold f
    rw [hr]
    have hi := hu i
    have hj := hu j
    field_simp
    nlinarith only [mul_nonneg (hp i j) (sq_nonneg (v i*u j - v j*u i))]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hpair i j
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f := fun i j => f j i),hf] at h
  change 2*(v ⬝ᵥ (P *ᵥ v)) ≤ _ at h
  linarith

theorem even_upper {u : ι → ℝ} (hu : ∀ i, 0 < u i) (hp : ∀ i j, 0 ≤ P i j)
    (hs : Pᵀ = P) (he : P *ᵥ u = c • u) (k : ℕ) :
    total (P^(2*k+2)) ≤ c^2 * total (P^(2*k)) := by
  have he2 : P^2 *ᵥ u = c^2 • u := by
    rw [pow_two,pow_two,← mulVec_mulVec,he,mulVec_smul,he,mul_smul]
  rw [show 2*k+2 = k+(2+k) by omega,pairing hs,pow_add,two_mul,pairing hs,
    ← mulVec_mulVec]
  exact rayleigh hu (entries_pow hp 2) (by rw [transpose_pow,hs]) he2 _

end
end Theory.KitaevPauli.Ring.Endpoint
