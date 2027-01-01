import GreenLimitKernel

/-!
# The source cannot mix different occupation counts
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

theorem uniform_nonneg (n : ℕ) (i : Green.Index n) : 0 ≤ uniform n i := by
  unfold uniform keep
  split <;> norm_num

theorem fixed_rows (hp : Green.Source P) (hc : keep (P *ᵥ uniform n) = c • uniform n)
    (hv : keep (P *ᵥ v) = c • v) (hs : Green.Supported v)
    {x y : Green.Index n} (hx : negative x) (hy : negative y)
    (hxy : P x y ≠ 0) : v x = v y := by
  let f := fun i j => P i j * (v i ^ 2 * uniform n j - v i * v j)
  have row (i : Green.Index n) : ∑ j, f i j = 0 := by
    by_cases hi : negative i
    · have h1 := congrFun hc i
      have h2 := congrFun hv i
      rw [keep_apply _ hi,Pi.smul_apply,smul_eq_mul,uniform_apply hi,mul_one] at h1
      rw [keep_apply _ hi,Pi.smul_apply,smul_eq_mul] at h2
      calc
        _ = v i ^ 2 * (P *ᵥ uniform n) i - v i * (P *ᵥ v) i := by
          simp only [mulVec,dotProduct,Finset.mul_sum,← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by unfold f;ring
        _ = 0 := by rw [h1,h2];ring
    simp [f,hs i hi]
  have tot : ∑ i, ∑ j, (f i j + f j i) = 0 := by
    rw [ConeWeights.sum_pairs]
    simp only [row,Finset.sum_const_zero,mul_zero]
  have eq (i j : Green.Index n) : f i j + f j i =
      P i j * uniform n i * uniform n j * (v i - v j)^2 := by
    have e : P j i = P i j := congrFun (congrFun hp.symmetric i) j
    unfold f
    rw [e]
    by_cases h : negative i
    · by_cases h' : negative j
      · rw [uniform_apply h,uniform_apply h']; ring
      rw [hs _ h',uniform_ok n _ h'];ring
    rw [hs _ h,uniform_ok n _ h];ring
  have nn (i j : Green.Index n) (_ : j ∈ Finset.univ) : 0 ≤ f i j + f j i := by
    rw [eq]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hp.positive _ _) (uniform_nonneg _ _))
      (uniform_nonneg _ _)) (sq_nonneg _)
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (nn i))).mp tot x (Finset.mem_univ _)
  have e := (Finset.sum_eq_zero_iff_of_nonneg (nn x)).mp h y (Finset.mem_univ _)
  rw [eq,uniform_apply hx,uniform_apply hy,mul_one,mul_one] at e
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left hxy))

theorem support_sum (hp : Green.Source P) (hg : Green.Resolvent (9/20) P G)
    (hc : keep (P *ᵥ uniform n) = c • uniform n)
    {x y : Green.Index n} (hx : negative x) (hy : negative y) (hxy : P x y ≠ 0) :
    ∑ j, z (x j) = ∑ j, z (y j) := by
  have hv : keep (P *ᵥ Green.op (9/20) n *ᵥ uniform n) =
      c • (Green.op (9/20) n *ᵥ uniform n) := by
    rw [← intertwine hp hg (uniform_ok n),hc,mulVec_smul]
  have he := fixed_rows hp hc hv (supports_op _ (uniform_ok n)) hx hy hxy
  rw [uniform_row _ hx,uniform_row _ hy] at he
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at he
  linarith only [he]

end
end Theory.KitaevPauli.Ring.GreenLimit
