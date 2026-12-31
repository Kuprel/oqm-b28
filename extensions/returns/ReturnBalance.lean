import ReturnExchange

/-!
# Exact loss in a single walk step

The deficit in the free-endpoint count is a sum over paths whose
two endpoints each contain just one occupied site.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.Returns
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem hamiltonian_all (ha : α ∈ Ioc (0:ℝ) (1/2)) (n k : ℕ) :
    hamiltonian (n+3) α *ᵥ dress (fromAll (parameter α) n k) =
      (-((2*α^2 : ℝ) : ℂ)) • dress (fromAll (parameter α) n (k+1)) +
      ((((n+3:ℕ):ℝ)/2 : ℝ) : ℂ) • dress (fromAll (parameter α) n k) := by
  have h := shift_dress ha (fromAll (parameter α) n k)
  rw [shift,sub_mulVec,smul_mulVec,one_mulVec] at h
  rw [fromAll,fromAll,pow_succ' (kernel _ n) k,← mulVec_mulVec]
  exact sub_eq_iff_eq_add.mp h

theorem loss (ha : α ∈ Ioc (0:ℝ) (1/2)) (n k : ℕ) :
    ((n+3:ℕ):ℝ)*paths (parameter α) n k - 4*α^2*paths (parameter α) n (k+1) =
    (2:ℝ)^(n+2) * (1-2*α)^2 * back (parameter α) n k := by
  apply Complex.ofReal_injective
  rw [← exchange_total ha,hamiltonian_all ha,mulVec_add,mulVec_smul,mulVec_smul,
    Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    dual_total,dual_total,sum_fromAll,sum_fromAll]
  push_cast
  ring

theorem balance_param (ha : α ∈ Ioc (0:ℝ) (1/2)) (n k : ℕ) :
    factor (parameter α) n * paths (parameter α) n k =
    paths (parameter α) n (k+1) +
      (2:ℝ)^(n+2)*(parameter α)^2*back (parameter α) n k := by
  have e := loss ha n k
  have h := ha.1
  rw [factor]
  apply mul_left_cancel₀ (show 4*α^2 ≠ 0 by positivity)
  have l : 4*α^2*(1+parameter α)^2 = 1 := by unfold parameter; field_simp; ring
  have r : 4*α^2*(parameter α)^2 = (1-2*α)^2 := by unfold parameter; field_simp; ring
  linear_combination e + (((n+3:ℕ):ℝ)*paths (parameter α) n k)*l -
    ((2:ℝ)^(n+2)*back (parameter α) n k)*r

theorem balance (hs : 0 ≤ s) (n k : ℕ) :
    factor s n * paths s n k =
    paths s n (k+1) + (2:ℝ)^(n+2)*s^2*back s n k := by
  let α := 1/(2*(1+s))
  have ha : α ∈ Ioc (0:ℝ) (1/2) := by
    constructor
    · unfold α; positivity
    · unfold α
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
  have hp : parameter α = s := by unfold parameter α; field_simp; ring
  simpa only [hp] using balance_param ha n k

end
end Theory.KitaevPauli.Ring.Returns
