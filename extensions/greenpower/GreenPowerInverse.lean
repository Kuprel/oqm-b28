import GreenRowsLimit
import SurvivalBounds

/-!
# A maximum principle and the nonnegative inverse on the odd sector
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

open Survival

def system (n : ℕ) (a : ℝ) := op n (parameter a)

theorem minimum (ha : a ∈ Ioo (0:ℝ) (1/2)) {v : Config n → ℝ}
    (h : ∀ i, 0 ≤ (system n a *ᵥ v) i) : ∀ i, 0 ≤ v i := by
  obtain ⟨u,hu,he⟩ := eigen_op ha n
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun j => v j / u j)
    Finset.univ_nonempty
  let r := v i / u i
  have hr : r * u i = v i := div_mul_cancel₀ _ (hu i).ne'
  have hv : ∀ j, r * u j ≤ v j := fun j => (le_div_iff₀ (hu j)).mp (hi j (Finset.mem_univ _))
  have hm : (system n a *ᵥ v) i ≤ (system n a *ᵥ (r • u)) i := by
    simp only [system,op,smul_mulVec,sub_mulVec,one_mulVec,Pi.smul_apply,Pi.sub_apply,
      smul_eq_mul,hr]
    apply mul_le_mul_of_nonneg_left _ (count_pos n).le
    apply sub_le_sub_left
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j)
      (kernel_nonneg (parameter_pos ha).le _ _ _)
  have eq := (h i).trans hm
  rw [system,mulVec_smul,he,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at eq
  have hr0 := nonneg_of_mul_nonneg_left eq (mul_pos (level_pos n ha) (hu i))
  exact fun j => (mul_nonneg hr0 (hu j).le).trans (hv j)

theorem unit (ha : a ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) : IsUnit (system n a) := by
  apply mulVec_injective_iff_isUnit.mp
  intro u v he
  apply le_antisymm
  · have h := minimum ha (v := v-u) (by rw [mulVec_sub,he,sub_self];exact fun _ => le_rfl)
    exact fun i => sub_nonneg.mp (h i)
  have h := minimum ha (v := u-v) (by rw [mulVec_sub,he,sub_self];exact fun _ => le_rfl)
  exact fun i => sub_nonneg.mp (h i)

theorem right (ha : a ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) : system n a * (system n a)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (unit ha n))

theorem nonnegative (ha : a ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    ∀ i j, 0 ≤ (system n a)⁻¹ i j := by
  intro i j
  apply minimum ha (v := fun x => (system n a)⁻¹ x j) _ i
  intro x
  change 0 ≤ (system n a * (system n a)⁻¹) x j
  rw [right ha,Matrix.one_apply]
  split <;> norm_num

end
end Theory.KitaevPauli.Ring.GreenPower
