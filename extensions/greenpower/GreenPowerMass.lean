import GreenPowerInverse

/-!
# Finite energy bounds from one scalar inverse moment
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.GreenPower
open UnsolvedTargets Single GreenRows
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {m k : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {label : Survival.Config n → ι} {Z V A B : Matrix ι ι ℝ}

theorem response (ha : a ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    ∃ v : Survival.Config n → ℝ, (∀ i, 0 < v i) ∧
      (system n a)⁻¹ *ᵥ v = (level n a)⁻¹ • v := by
  obtain ⟨u,hu,he⟩ := eigen_op ha n
  refine ⟨u,hu,?_⟩
  apply mulVec_injective_iff_isUnit.mpr (unit ha n)
  rw [mulVec_mulVec,right ha,one_mulVec,mulVec_smul,system,he,
    inv_smul_smul₀ (level_pos n ha).ne']

def mass (n k : ℕ) (a : ℝ) := Survival.total (((system n a)⁻¹)^k)

theorem bounds (ha : a ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    (level n a)⁻¹ ^ k ≤ mass n k a ∧
      mass n k a ≤ 2^(n+3) * (level n a)⁻¹ ^ k := by
  obtain ⟨v,hv,he⟩ := response ha n
  have hp := (inv_pos.mpr (level_pos n ha)).le
  have hs : ((system n a)⁻¹)ᵀ = (system n a)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,system,op_symm]
  have h := Survival.power_bounds hv (fun i => (hv i).le)
    ⟨⟨ref n,ref_neg n⟩,hv _⟩ hp (nonnegative ha n) hs he.le he k
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right (Survival.card_bound n) (pow_nonneg hp _))⟩

def score (n k : ℕ) (a : ℝ) := (count n / (2*a^2))^k * mass n k a

theorem score_bounds (ha : a ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    1 ≤ ringE a n ^ k * score n k a ∧ ringE a n ^ k * score n k a ≤ 2^(n+3) := by
  have hp := pow_pos (level_pos n ha) k
  have h := bounds ha n k
  have h1 : level n a ^ k * ((level n a)⁻¹ ^ k) = 1 := by
    rw [inv_pow,mul_inv_cancel₀ hp.ne']
  have e : ringE a n ^ k * score n k a = level n a ^ k * mass n k a := by
    rw [score,← mul_assoc,← mul_pow,level]
    ring_nf
  rw [e]
  constructor
  · exact h1.ge.trans (mul_le_mul_of_nonneg_left h.1 hp.le)
  have v := mul_le_mul_of_nonneg_left h.2 hp.le
  rwa [mul_left_comm _ ((2:ℝ)^(n+3)),h1,mul_one] at v

end
end Theory.KitaevPauli.Ring.GreenPower
