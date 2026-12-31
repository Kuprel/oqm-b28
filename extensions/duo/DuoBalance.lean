import DuoExchange

/-!
# An exact balance with unequal forward and reverse weights
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Duo
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

theorem step_free (hx : 0 ≤ x) (hy : 0 ≤ y) (n k : ℕ) :
    dress (free x y n (k+1)) = (normal x y n:ℂ) • dress (free x y n k) -
      (1/4:ℂ) • (blade x y n ^ 2 *ᵥ dress (free x y n k)) := by
  have h := forward_dress hx hy (free x y n k)
  rw [upstairs,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec] at h
  rw [free,iterate]
  exact h.symm

theorem two_balance (hx : 0 ≤ x) (hy : 0 ≤ y) (n k : ℕ) :
    normal x y n * sumFree x y n k =
      sumFree x y n (k+1) + 2^(n+2)*(x*y*pinned y x n k) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat,sumFree]
  rw [← dual_total,← dual_total,step_free hx hy,mulVec_sub,mulVec_smul,mulVec_smul,
    Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,bridge hx hy]
  push_cast
  ring

theorem same_step (s : ℝ) (w : Config n → ℝ) :
    forward s s w = kernel s n *ᵥ w := by
  rw [forward,sub_self,zero_div,zero_smul,add_zero,show (s+s)/2 = s by ring]

theorem same_iters (s : ℝ) (w : Config n → ℝ) (k : ℕ) :
    iterate s s w k = kernel s n ^ k *ᵥ w := by
  induction k with
  | zero => rw [iterate,pow_zero,one_mulVec]
  | succ k ih => rw [iterate,same_step,ih,mulVec_mulVec,pow_succ']

theorem same_paths (s : ℝ) (n k : ℕ) :
    sumFree s s n k = paths s n k := by
  simp only [sumFree,free,same_iters]
  exact sum_fromAll s n k

theorem same_normal (s : ℝ) (n : ℕ) :
    normal s s n = factor s n := by rw [normal,factor,sq,mul_assoc]

theorem normal_pos (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) : 0 < normal x y n := by
  unfold normal
  positivity

end
end Theory.KitaevPauli.Ring.Duo
