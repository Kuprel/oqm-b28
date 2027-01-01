import GreenLimitFibers

/-!
# The product trial function is an eigenvector of every admissible source
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.GreenLimit
open KitaevCut UnsolvedTargets ConeLimit Single
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {u v w : Green.Vec n} {P G H : Green.Mat n}

def countEmpty (x : Bits N) : ℕ := ∑ i, if x i = 0 then 0 else 1

theorem zero_count (x : Bits N) : 2 * (countEmpty x : ℝ) + ∑ i, z (x i) = N := by
  calc
    _ = ∑ _ : Fin N, (1:ℝ) := by
      simp only [countEmpty,Nat.cast_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold z
      split <;> norm_num
    _ = _ := by simp

theorem amp_formula (x : Bits N) : amp x = 2 ^ countEmpty x := by
  unfold amp countEmpty
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  unfold value
  split <;> norm_num

theorem amp_same {x y : Bits N} (h : ∑ i, z (x i) = ∑ i, z (y i)) :
    amp x = amp y := by
  have e : (countEmpty x : ℝ) = countEmpty y := by linarith only [h,zero_count x,zero_count y]
  rw [amp_formula,amp_formula,Nat.cast_injective (R := ℝ) e]

def product (n : ℕ) : Green.Vec n := keep amp

theorem product_ok (n : ℕ) : Green.Supported (product n) := keep_ok _

theorem product_nonneg (n : ℕ) (x : Green.Index n) : 0 ≤ product n x := by
  unfold product keep
  split
  · exact (amp_pos _).le
  exact le_rfl

theorem product_signed (n : ℕ) :
    ConeWeights.signedLift (product n) = trial (n+3) := by
  funext x
  rw [ConeWeights.signedLift,trial]
  by_cases h : negative x
  · rw [product,keep_apply _ h,ite_eq_left h]
  rw [product_ok _ _ h,ite_eq_right h,mul_zero,Complex.ofReal_zero]

theorem source_product (hp : Green.Source P) (hg : Green.Resolvent (9/20) P G)
    (hh : Green.Resolvent (5/11) P H) :
    ∃ c : ℝ, 0 < c ∧ keep (P *ᵥ product n) = c • product n := by
  obtain ⟨c,hc,he⟩ := positive_constant hp hg hh
  refine ⟨c,hc,?_⟩
  funext x
  by_cases hx : negative x
  · have e := congrFun he x
    rw [keep_apply _ hx,Pi.smul_apply,smul_eq_mul,uniform_apply hx,mul_one] at e
    rw [keep_apply _ hx,Pi.smul_apply,smul_eq_mul,← e]
    simp only [mulVec,dotProduct,Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : negative y
    · by_cases h : P x y = 0
      · rw [h,zero_mul,zero_mul,zero_mul]
      rw [uniform_apply hy,mul_one,product,keep_apply _ hy,keep_apply _ hx,
        amp_same (support_sum hp hg he hx hy h)]
    rw [product_ok _ _ hy,uniform_ok _ _ hy,mul_zero,zero_mul]
  rw [keep_ok _ _ hx,Pi.smul_apply,product_ok _ _ hx,smul_zero]

end
end Theory.KitaevPauli.Ring.GreenLimit
