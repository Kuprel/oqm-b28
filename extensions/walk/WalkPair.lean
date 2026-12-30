import WalkRate

/-!
# Two vacuum columns determine the sign of the response
-/
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace Theory.KitaevCut.Walk
open Splice _root_.Theory.KitaevCut.Localization Descent Filter Matrix Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}

def pair (t : ℝ) (n m : ℕ) : ℝ :=
  ((step t n)^m *ᵥ (direction n *ᵥ blank n)) ⬝ᵥ (direction n *ᵥ run t n m)

theorem affine_arm (t : ℝ) (n : ℕ) :
    arm t n = arm 0 n + t • direction n := by
  rw [arm,arm,affine t 0,sub_zero]
  abel

theorem start (t : ℝ) (n : ℕ) :
    arm t n *ᵥ blank n = t • (direction n *ᵥ blank n) := by
  have ha := affine_arm 1 n
  obtain ⟨_,hsite⟩ := has_site zero_lt_one n
  have hs : (arm 0 n)ᵀ = arm 0 n := by
    have he : arm 0 n = arm 1 n - direction n := by rw [ha, one_smul,add_sub_cancel_right]
    rw [he,transpose_sub,hsite.dsym,direction_symm]
  have hv : arm 0 n *ᵥ blank n = 0 := by
    funext i
    rw [← dotProduct_single_one (arm 0 n *ᵥ blank n) i,← symm_dot hs,blank,
      single_one_dotProduct,vacuum]
    simp
  rw [affine_arm t n,add_mulVec,hv,zero_add,smul_mulVec]

theorem commute (t : ℝ) (n m : ℕ) :
    arm t n * step t n ^ m = step t n ^ m * arm t n := by
  have h : Commute (arm t n) (step t n) := by
    show _ * _ = _ * _
    rw [step,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,mul_assoc]
  exact h.pow_right m

theorem charge_run (t : ℝ) (n m : ℕ) :
    arm t n *ᵥ run t n m = t • (step t n^m *ᵥ (direction n *ᵥ blank n)) := by
  rw [run,mulVec_mulVec,commute,← mulVec_mulVec,start,mulVec_smul]

theorem response_pair (t : ℝ) (n m : ℕ) :
    response t (run t n m) = 2 * (t * pair t n m) / ((n:ℝ)+1) := by
  rw [response,charge_run,smul_dotProduct,smul_eq_mul,pair]

theorem response_normal {v : Cube n → ℝ} (h : 0 < v ⬝ᵥ v) (t : ℝ) :
    response t (normalize v) = (v ⬝ᵥ v)⁻¹ * response t v := by
  rw [normalize,response,response,mulVec_smul,mulVec_smul,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc _ _ (_ ⬝ᵥ _),
    ← pow_two,inv_pow,Real.sq_sqrt h.le]
  ring

theorem direction_test (ht : 0 < t) (hn : 0 < n) (hk : 0 < k)
    (h : 0 ≤ pair t n (k*n)) (hh : height t / ((k:ℝ)+1) ≤ r) :
    Trial n t r := by
  have hp := (run_bound ht hn hk).1
  refine ⟨_,unit hp,(error_bound ht hn hk).trans (by gcongr),?_⟩
  have hr : 0 ≤ r := le_trans (by unfold height; positivity) hh
  rw [response_normal hp,response_pair]
  exact (neg_nonpos.mpr hr).trans (by positivity)

end
end Theory.KitaevCut.Walk
