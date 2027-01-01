import GreenPowerSingle

/-!
# Computing a scalar inverse moment by pairing two shorter columns
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.GreenHalf
open UnsolvedTargets Single GreenRows GreenPower
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {m k : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {label : Survival.Config n → ι} {Z V A B : Matrix ι ι ℝ}

open Survival (Config total)

def image (n k : ℕ) (a : ℝ) := ((system n a)⁻¹)^k *ᵥ (1 : Config n → ℝ)

theorem symmetric (n k : ℕ) (a : ℝ) : (((system n a)⁻¹)^k)ᵀ = ((system n a)⁻¹)^k := by
  rw [transpose_pow,transpose_nonsing_inv,system,op_symm]

omit [DecidableEq ι] in
theorem total_form (M : Matrix ι ι ℝ) :
    (1 : ι → ℝ) ⬝ᵥ (M *ᵥ 1) = total M := by
  simp [total,dotProduct,mulVec]

theorem moment_pair (m k : ℕ) (a : ℝ) (n : ℕ) :
    image n m a ⬝ᵥ image n k a = mass n (m+k) a := by
  rw [mass,← total_form,pow_add,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
    symmetric]
  rfl

theorem half_total (hr : Rows label Z V) (ha : a ∈ Ioo (0:ℝ) (1/2)) {p : ℝ}
    {w : ℕ → ι → ℝ} (h : Column Z V k (arg n a) p w) (hm : m ≤ k) :
    ∑ x, w m (label x) * w k (label x) = p^(m+k) * mass n (m+k) a := by
  have e : (mark label *ᵥ w m) ⬝ᵥ (mark label *ᵥ w k) =
      p^(m+k) * mass n (m+k) a := by
    rw [column_lift hr ha h hm,column_lift hr ha h le_rfl,smul_dotProduct,
      dotProduct_smul,smul_eq_mul,smul_eq_mul,pow_add,mul_assoc,← moment_pair]
    rfl
  simpa [mark,mulVec,dotProduct,ite_mul] using e

end
end Theory.KitaevPauli.Ring.GreenHalf
