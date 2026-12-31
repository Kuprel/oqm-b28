import CubicBalance

/-!
# A lower bound for the cubic test of the reversed square
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Cubic
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Boundary Susceptibility Amplified
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {A : Mat n} {v f : Cube n → ℝ}

theorem entry_pair (ht : 1/8 ≤ t) (hs : Aᵀ = A) (ha : ∀ i j, 0 ≤ A i j)
    (hv : 0 ≤ v) (hf : 0 ≤ f) (i j : Cube n) :
    (2*t+4)*entry A (layer v f 2) (layer v f 1) i j ≤
    2*t*entry A (layer v f 3) v i j +
      (4*(1+t)-3/16)*entry A (half v f) (half v f) i j := by
  have h := mul_le_mul_of_nonneg_left (pair_cubic ht (hf i) (hf j))
    (mul_nonneg (ha i j) (mul_nonneg (hv i) (hv j)))
  unfold entry layer half
  rw [symmetric_value hs i j]
  linarith only [h]

theorem pair_sum (ht : 1/8 ≤ t) (hs : Aᵀ = A) (ha : ∀ i j, 0 ≤ A i j)
    (hv : 0 ≤ v) (hf : 0 ≤ f) :
    (2*t+4)*(layer v f 2 ⬝ᵥ (A *ᵥ layer v f 1)) ≤
    2*t*(layer v f 3 ⬝ᵥ (A *ᵥ v)) +
      (4*(1+t)-3/16)*(half v f ⬝ᵥ (A *ᵥ half v f)) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => entry_pair ht hs ha hv hf i j
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_entry] at h
  linarith only [h]

theorem pair_upper (ht : 1/8 ≤ t) {v f : Cube (n+1) → ℝ} (hv : 0 ≤ v) (hf : 0 ≤ f) :
    (2*t+4)*(layer v f 2 ⬝ᵥ (J (n+1) *ᵥ layer v f 1)) ≤
    2*t*(layer v f 3 ⬝ᵥ (J (n+1) *ᵥ v)) +
      (4*(1+t)-3/16)*(layer v f 3 ⬝ᵥ v) := by
  have p : 0 < t := by linarith
  have q := endpoint p n
  apply (pair_sum ht (pair_tr n) q.jpos hv hf).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  rw [← half_sq hf]
  exact q.jle _

theorem barrier_sym (ht : 0 < t) (n : ℕ) : (barrier t n)ᵀ = barrier t n := by
  rw [barrier,transpose_add,transpose_smul,pair_tr,mass_tr ht]

theorem lower (ht : 1/8 ≤ t) {f : Cube (n+1) → ℝ} (hf : 0 ≤ f) :
    3/16*(layer (u t n) f 3 ⬝ᵥ u t n) ≤
      layer (u t n) f 2 ⬝ᵥ (mass t n *ᵥ layer (u t n) f 1) := by
  have p : 0 < t := by linarith
  have h := balance (barrier_sym p n) (barrier_neg p n) (u_pos p n) hf
  rw [barrier_ground p,barrier,add_mulVec,smul_mulVec] at h
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul] at h
  linarith only [h,pair_upper ht (u_pos p n) hf]

end
end Theory.KitaevCut.Cubic
