import FrontierInteger
import Kitaev.Modulus

/-!
# Finite-ring square-root bound

The comparison proof follows Kitaev/Modulus.lean, making the intermediate
finite-size estimates public here for use before taking the density limit.
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe
open Matrix Filter Set ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevCut KitaevLimit
open scoped ComplexOrder Real Topology
noncomputable section

theorem charge_compare (N : ℕ) [NeZero N] (α β : ℝ) :
    (β : ℂ) • charge N α = (α : ℂ) • charge N β + ((β-α : ℝ) : ℂ) • bsum N := by
  unfold charge bsum
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sub, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  module

theorem sqrt_nsq_add {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    √(nsq (x+y)) ≤ √(nsq x) + √(nsq y) := by
  have t := norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y)
  rw [← WithLp.toLp_add, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2] at t
  exact t

theorem sqrt_nsq_smul {ι : Type} [Fintype ι] (c : ℝ) (x : ι → ℂ) :
    √(nsq ((c : ℂ) • x)) = |c| * √(nsq x) := by
  rw [nsq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Complex.norm_real, Real.norm_eq_abs]

theorem bsum_norm {N : ℕ} (x : Bits N → ℂ) :
    nsq (bsum N *ᵥ x) = N * nsq x := by
  have h := nsq_mulVec bsum_herm x
  rw [bsum_sq, smul_mulVec, one_mulVec, dotProduct_smul, nsq_star, smul_eq_mul] at h
  exact_mod_cast h.symm

theorem charge_lower {ι : Type} [Fintype ι] [DecidableEq ι]
    {Q : Mat ι} {E : ℝ} (h : Qᴴ = Q) (he : Bottom (energy Q) E) (v : ι → ℂ) :
    2 * E * nsq v ≤ nsq (Q *ᵥ v) := by
  have key := he.1.dotProduct_mulVec_nonneg v
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, nsq_star,
    energy, smul_mulVec, dotProduct_smul, nsq_mulVec h, smul_eq_mul, smul_eq_mul] at key
  have h' : (0:ℝ) ≤ 1/2 * nsq (Q *ᵥ v) - E * nsq v := by
    simpa using (Complex.le_def.mp key).1
  linarith only [h']

theorem charge_attained {ι : Type} [Fintype ι] [DecidableEq ι]
    {Q : Mat ι} {E : ℝ} (h : Qᴴ = Q) (he : Bottom (energy Q) E) :
    ∃ v, 0 < nsq v ∧ nsq (Q *ᵥ v) = 2 * E * nsq v := by
  obtain ⟨_, v, hv, eig⟩ := he
  refine ⟨v, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  · have eq := congrArg (fun w => star v ⬝ᵥ w) eig
    rw [energy, smul_mulVec, dotProduct_smul, nsq_mulVec h, dotProduct_smul, nsq_star,
      smul_eq_mul, smul_eq_mul] at eq
    apply Complex.ofReal_inj.mp
    push_cast
    linear_combination 2 * eq

theorem ring_sqrt_le {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (n : ℕ) :
    β * √(2 * ringE α n) ≤ α * √(2 * ringE β n) + |β-α| * √((n+3 : ℕ) : ℝ) := by
  have qa := charge_herm (L := n+3) (by omega) α
  have qb := charge_herm (L := n+3) (by omega) β
  obtain ⟨v, hv, eq⟩ := charge_attained qb (ring_bottom β n)
  have c := congrArg (fun Q => Q *ᵥ v) (charge_compare (n+3) α β)
  rw [smul_mulVec, add_mulVec, smul_mulVec, smul_mulVec] at c
  have hi := sqrt_nsq_add ((α : ℂ) • (charge (n+3) β *ᵥ v))
    (((β-α : ℝ) : ℂ) • (bsum (n+3) *ᵥ v))
  rw [← c, sqrt_nsq_smul, sqrt_nsq_smul, sqrt_nsq_smul, abs_of_nonneg hb, abs_of_nonneg ha,
    eq, bsum_norm, Real.sqrt_mul' _ hv.le, Real.sqrt_mul' _ hv.le] at hi
  have lo := Real.sqrt_le_sqrt (charge_lower qa (ring_bottom α n) v)
  rw [Real.sqrt_mul' _ hv.le] at lo
  apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr hv)).mp
  rw [add_mul, mul_assoc, mul_assoc α, mul_assoc |β-α|]
  exact (mul_le_mul_of_nonneg_left lo hb).trans hi

end
end Theory.KitaevPauli.Ring.Probe
