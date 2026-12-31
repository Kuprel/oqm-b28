import ExcursionPower
import ExcursionStable

/-!
# Two affine blocks

The first block is the shifted tail. Reversing the first pin yields the
second block, with an upper bound smaller by a positive amount.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Excursions
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Susceptibility
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def peak (t : ℝ) (n : ℕ) :=
  (((n+1:ℕ):ℝ)+1) * Walk.height t + (8+4*t) - value t n^2

def upper (t : ℝ) (n : ℕ) : Mat (n+1) :=
  Walk.step t (n+1) + (8+4*t) • (1 : Mat (n+1))

def lower (t : ℝ) (n : ℕ) : Mat (n+1) :=
  Walk.step t (n+1) + (4:ℝ) • (1 + J (n+1))

theorem peak_gap (ht : 0 < t) (n : ℕ) : 0 < peak t n - 4*t := by
  have hr := Walk.rate_pos ht (n+1)
  have hg := ground ht n
  rw [Walk.rate,Descent.level,← signed_signal ht hg] at hr
  have h : 0 < ((n+1:ℕ):ℝ)+1 := by positivity
  rw [mul_sub,mul_div_cancel₀ _ h.ne'] at hr
  unfold peak
  linarith only [hr]

theorem peak_pos (ht : 0 < t) (n : ℕ) : 0 < peak t n := by
  linarith only [peak_gap ht n,ht]

theorem upper_tr (ht : 0 < t) (n : ℕ) : (upper t n)ᵀ = upper t n := by
  rw [upper,transpose_add,Walk.step_symm ht,transpose_smul,transpose_one]

theorem lower_tr (ht : 0 < t) (n : ℕ) : (lower t n)ᵀ = lower t n := by
  rw [lower,transpose_add,Walk.step_symm ht,transpose_smul,transpose_add,
    transpose_one,pair_tr]

theorem upper_pos (ht : 0 < t) (v : Cube (n+1) → ℝ) : 0 ≤ v ⬝ᵥ (upper t n *ᵥ v) := by
  rw [upper,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  exact add_nonneg (Walk.step_pos ht v) (mul_nonneg (by positivity) (dot_self_nonneg v))

theorem lower_pos (ht : 0 < t) (v : Cube (n+1) → ℝ) : 0 ≤ v ⬝ᵥ (lower t n *ᵥ v) := by
  rw [lower,add_mulVec,smul_mulVec,add_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,
    smul_eq_mul,dotProduct_add]
  have h := endpoint ht n
  linarith only [Walk.step_pos ht v,Walk.antiform h.jpos h.jle v]

theorem upper_bound (ht : 0 < t) (v : Cube (n+1) → ℝ) :
    v ⬝ᵥ (upper t n *ᵥ v) ≤ peak t n * (v ⬝ᵥ v) := by
  rw [upper,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,
    Walk.step_form ht,peak]
  linarith only [(ground ht n).least v]

theorem lower_eq (t : ℝ) (n : ℕ) : lower t n = peak t n • 1 - mass t n := by
  rw [lower,Walk.step,peak,mass,shifted]
  module

theorem lower_bound (ht : 0 < t) (v : Cube (n+1) → ℝ) :
    v ⬝ᵥ (lower t n *ᵥ v) ≤ (peak t n - 4*t) * (v ⬝ᵥ v) := by
  rw [lower_eq,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul]
  linarith only [mass_low ht n v]

theorem upper_eigen (t : ℝ) (v : Cube (n+1) → ℝ) :
    upper t n *ᵥ v = peak t n • v ↔
    (arm t (n+1) * arm t (n+1)) *ᵥ v = value t n^2 • v := by
  rw [upper,Walk.step,peak,add_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,
    sub_smul,sub_add_eq_add_sub,← add_smul,sub_right_inj]

theorem lower_solution (ht : 0 < t) (n : ℕ) :
    lower t n *ᵥ Susceptibility.response t n + (2:ℝ) • source t n =
      peak t n • Susceptibility.response t n := by
  rw [lower_eq,sub_mulVec,smul_mulVec,one_mulVec,response_eq ht,sub_add_cancel]

end
end Theory.KitaevCut.Excursions
