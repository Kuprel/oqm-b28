import ResetEven

/-!
# Positive limit and absence of an alternating part
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Reset
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

variable {u v : Vec n} {P : Table n}

theorem flat_lower (hu : ∀ i, 0 < u i) (hp : ∀ i j, 0 ≤ P i j)
    (he : P *ᵥ u = u) (k : ℕ) :
    (∑ i, u i)⁻¹ • u ≤ P^k *ᵥ flat n := by
  have ht : 0 < ∑ i, u i := Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
  induction k with
  | zero =>
    rw [pow_zero,one_mulVec]
    intro i
    rw [Pi.smul_apply,smul_eq_mul,inv_mul_le_iff₀ ht,flat,mul_one]
    exact Finset.single_le_sum (f:=u) (fun j _ => (hu j).le) (Finset.mem_univ _)
  | succ k ih =>
    rw [pow_succ',← mulVec_mulVec]
    calc
      _ = P *ᵥ ((∑ i, u i)⁻¹ • u) := by rw [mulVec_smul,he]
      _ ≤ _ := fun i => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hp i j)

theorem endVec_pos (hu : ∀ i, 0 < u i) (hp : ∀ i j, 0 ≤ P i j)
    (hs : Pᵀ = P) (he : P *ᵥ u = u) (i : Config n) : 0 < endVec P (flat n) i := by
  have h := tendsto_pi_nhds.mp (tendsto_even hu hp hs he (flat n)) i
  have ht : 0 < ∑ j, u j := Finset.sum_pos (fun j _ => hu j) Finset.univ_nonempty
  exact lt_of_lt_of_le (mul_pos (inv_pos.mpr ht) (hu i))
    (ge_of_tendsto h (.of_forall fun k => flat_lower hu hp he (2*k) i))

theorem no_reverse (hu : ∀ i, 0 < u i) (hp : ∀ i j, 0 ≤ P i j)
    (hs : Pᵀ = P) (he : P *ᵥ u = c • u) (hc : 0 ≤ c)
    (h : P *ᵥ v = (-(c+2)) • v) : v = 0 := by
  have hq := contract hu hp hs he v
  rw [h,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul] at hq
  have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  apply dotProduct_self_eq_zero.mp
  nlinarith only [hq,hv,mul_nonneg hc hv]

end
end Theory.KitaevPauli.Ring.Reset
