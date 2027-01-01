import GreenPowerCompare
import GreenPowerShort

/-!
# Computing the scalar with one column on a consistent partition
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

structure Column (Z V : Matrix ι ι ℝ) (k : ℕ) (y p : ℝ) (w : ℕ → ι → ℝ) : Prop where
  start : w 0 = 1
  step : ∀ j < k, pencil Z V y *ᵥ w (j+1) = p • w j

theorem column_lift (hr : Rows label Z V) (ha : a ∈ Ioo (0:ℝ) (1/2)) {p : ℝ}
    {w : ℕ → ι → ℝ} (h : Column Z V k (arg n a) p w) {j : ℕ} (hj : j ≤ k) :
    mark label *ᵥ w j = p^j • (((system n a)⁻¹)^j *ᵥ (1 : Survival.Config n → ℝ)) := by
  induction j with
  | zero =>
    rw [h.start,pow_zero,pow_zero,one_mulVec,one_smul]
    funext x
    simp [mark,mulVec,dotProduct]
  | succ j ih =>
    apply mulVec_injective_iff_isUnit.mpr (unit ha n)
    rw [mulVec_smul,pow_succ' _ j,pow_succ' _ j,mulVec_mulVec,
      mulVec_mulVec,← Matrix.mul_assoc,right ha,Matrix.one_mul]
    rw [system,hr.intertwine,← mulVec_mulVec,← arg,h.step _ hj,
      mulVec_smul,ih (by omega),smul_smul]
    rfl

theorem column_total (hr : Rows label Z V) (ha : a ∈ Ioo (0:ℝ) (1/2)) {p : ℝ}
    {w : ℕ → ι → ℝ} (h : Column Z V k (arg n a) p w) :
    ∑ x, w k (label x) = p^k * mass n k a := by
  have hm := congrArg (fun v : Survival.Config n → ℝ => ∑ x, v x)
    (column_lift hr ha h (j := k) le_rfl)
  simpa [mark,mulVec,dotProduct,mass,Survival.total,ite_mul,Finset.mul_sum] using hm

theorem column_pass (hr : Rows label Z V) (ha : a ∈ Ioo (0:ℝ) (1/2)) {p : ℝ}
    (hp : 0 < p) {w : ℕ → ι → ℝ} (h : Column Z V k (arg n a) p w) :
    1 ≤ score n k a ↔ (2 * a^2 * p)^k ≤ count n^k * ∑ x, w k (label x) := by
  rw [column_total hr ha h,score]
  have ca := ha.1
  rw [div_pow,mul_pow (2*a^2) p,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
  constructor
  · intro hb
    linarith only [mul_le_mul_of_nonneg_right hb (pow_nonneg hp.le k)]
  intro hb
  apply le_of_mul_le_mul_right _ (pow_pos hp k)
  linarith only [hb]

end
end Theory.KitaevPauli.Ring.GreenPower
