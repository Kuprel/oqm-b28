import ArrowPencil

/-!
# How a single inserted move changes the vacuum comparison
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Arrow
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def scale (n : ℕ) (t : ℝ) := 1 + radius n t 0

variable {u : Vec n}

theorem scale_eq (n : ℕ) (t : ℝ) :
    scale n t = 1 + (n:ℝ)*(2+t)^2 + (t-1)^2 := by
  rw [scale,radius,level]
  ring

theorem scale_pos (ht : 0 < t) (n : ℕ) : 0 < scale n t := by
  rw [scale_eq]
  positivity

theorem mode (ht : 0 < t) (hu : Good (D t n) u 0) :
    walk n t *ᵥ u = scale n t • u := by
  rw [walk,add_mulVec,one_mulVec,layer_mode ht hu,scale,add_smul,one_smul]

theorem powers (ht : 0 < t) (hu : Good (D t n) u 0) (k : ℕ) :
    walk n t ^ k *ᵥ u = scale n t ^ k • u := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_mulVec,one_smul]
  | succ k ih =>
    rw [pow_succ,pow_succ,← mulVec_mulVec,mode ht hu,mulVec_smul,ih,smul_smul,mul_comm]

theorem square_eq (ht : 0 < t) (n : ℕ) :
    D t n * D t n = scale n t • (1 : Mat n) - walk n t := by
  rw [eq_sub_of_add_eq (scalar_identity ht n),scale,radius,walk]
  module

theorem commute (ht : 0 < t) (n : ℕ) :
    Commute (D t n) (walk n t) := by
  rw [show walk n t = scale n t • (1 : Mat n) - D t n * D t n by
    rw [square_eq ht n,sub_sub_cancel]]
  show _ * _ = _ * _
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,mul_one,Matrix.mul_assoc]

theorem on_root (ht : 0 < t) (hu : Good (D t n) u 0) :
    walk n t *ᵥ (skew n *ᵥ u) - scale n t • (skew n *ᵥ u) =
      (4:ℝ) • (D t n *ᵥ (forward n *ᵥ u)) := by
  have hz : D t n *ᵥ u = 0 := by rw [hu.eig,zero_smul]
  have hv := congrArg (fun A : Mat n => A *ᵥ u) (charge n t)
  simp only [add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,hz,mulVec_zero,
    add_zero] at hv
  have hc := congrArg (fun A : Mat n => A *ᵥ (skew n *ᵥ u)) (square_eq ht n)
  simp only [← mulVec_mulVec,hv,mulVec_sub,mulVec_smul,hz,smul_zero,zero_sub,
    sub_mulVec,smul_mulVec,one_mulVec] at hc
  rw [neg_eq_iff_eq_neg.mp hc,neg_sub]

def flow (t : ℝ) (k : ℕ) (x : Vec n) :=
  (scale n t)⁻¹ ^ k * (walk n t ^ k *ᵥ (skew n *ᵥ x)) (vac n)

theorem difference (ht : 0 < t) (hu : Good (D t n) u 0) (k : ℕ) :
    flow t (k+1) u - flow t k u =
      (scale n t)⁻¹ ^ (k+1) * 4 *
      (D t n *ᵥ (walk n t ^ k *ᵥ (forward n *ᵥ u))) (vac n) := by
  have e := congrArg (fun x : Vec n => walk n t ^ k *ᵥ x) (on_root ht hu)
  simp only [mulVec_sub,mulVec_smul] at e
  rw [mulVec_mulVec,← pow_succ,mulVec_mulVec (forward n *ᵥ u),← ((commute ht n).pow_right k).eq] at e
  have hf := congrFun e (vac n)
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← mulVec_mulVec] at hf
  rw [flow,flow,mul_assoc _ 4,← hf,mul_sub]
  congr 1
  rw [pow_succ ((scale n t)⁻¹),mul_assoc,inv_mul_cancel_left₀ (scale_pos ht n).ne']

end
end Theory.KitaevCut.Arrow
