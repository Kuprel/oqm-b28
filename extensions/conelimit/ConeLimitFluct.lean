import ConeLimitRow

/-!
# Energy concentration for the restricted product
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Theory.KitaevPauli.Ring.ConeLimit
open InverseCone ConeWeights ConeSquare KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}

variable [NeZero N]

def errVec (a : ℝ) (N : ℕ) [NeZero N] : Bits N → ℂ :=
  hamiltonian N a *ᵥ trial N - ((mean a * N : ℝ):ℂ) • trial N

theorem err_apply (hN : 2 < N) (a : ℝ) (x : Bits N) :
    errVec a N x = (fluct a x : ℂ) * trial N x := by
  have h : fluct a x = ∑ i, step a i x - mean a * N := by
    rw [fluct]
    simp only [centered,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
      Finset.card_univ,Fintype.card_fin]
    rw [mul_comm (N:ℝ)]
  rw [errVec,Pi.sub_apply,spin_action hN,Pi.smul_apply,smul_eq_mul,h,
    Complex.ofReal_sub,sub_mul]

theorem err_bound (hN : 2 < N) (ha : a = 5/11 ∨ a = 1/2) :
    nsq (errVec a N) ≤ 100 * N * nsq (trial N) := by
  apply le_trans _ (restricted_variance hN ha)
  refine Finset.sum_le_sum fun x _ => ?_
  rw [err_apply hN,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    norm_trial,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  split
  · exact le_rfl
  exact (weight_pos _).le

theorem product_pairing (ha : a = 5/11 ∨ a = 1/2) (v : Vec n)
    (hv : 10^10 * nsq v ≤ ((n+3:ℕ):ℝ) * nsq (trial (n+3))) :
    |(star v ⬝ᵥ (hamiltonian (n+3) a *ᵥ trial (n+3))).re -
      mean a * ((n+3:ℕ):ℝ) * (star v ⬝ᵥ trial (n+3)).re| ≤
      ((n+3:ℕ):ℝ) * nsq (trial (n+3)) / 10000 := by
  have h := err_bound (N := n+3) (by omega) ha
  have f (c : ℝ) := size_nonneg (errVec a (n+3) - (c:ℂ) • v)
  simp only [size_sub_smul] at f
  have e : (star v ⬝ᵥ errVec a (n+3)).re =
      (star v ⬝ᵥ (hamiltonian (n+3) a *ᵥ trial (n+3))).re -
        mean a * ((n+3:ℕ):ℝ) * (star v ⬝ᵥ trial (n+3)).re := by
    simp only [errVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,Complex.sub_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [← e,abs_le]
  constructor
  · linarith only [h,hv,f (-10^6)]
  · linarith only [h,hv,f (10^6)]

theorem trial_energy (ha : a = 5/11 ∨ a = 1/2) (hn : 10^10 ≤ ((n+3:ℕ):ℝ)) :
    |nsq (charge (n+3) a *ᵥ trial (n+3)) / 2 -
      mean a * ((n+3:ℕ):ℝ) * nsq (trial (n+3))| ≤
      ((n+3:ℕ):ℝ) * nsq (trial (n+3)) / 10000 := by
  have e := product_pairing (n := n) ha (trial (n+3))
    (mul_le_mul_of_nonneg_right hn (size_nonneg _))
  rw [nsq_star,Complex.ofReal_re,hamiltonian,pow_two,smul_mulVec,dotProduct_smul,
    nsq_mulVec (charge_herm (by omega) _)] at e
  simpa [div_eq_mul_inv,mul_comm (1/2:ℝ),mul_comm (2:ℝ)⁻¹] using e

end
end Theory.KitaevPauli.Ring.ConeLimit
