import DuoLift
import DuoVacuum

/-!
# Exchanging the two colors and the two boundary vectors
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Duo
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

def swapCharge (x y : ℝ) (n : ℕ) : Register (n+3) :=
  blade y x n * dual (n+3)

theorem swap_blade (x y : ℝ) (n : ℕ) :
    swapCharge x y n * blade x y n = blade y x n * swapCharge x y n := by
  rw [swapCharge,mul_assoc,blade_dual]

theorem swap_step (x y : ℝ) (n : ℕ) :
    swapCharge x y n * upstairs x y n = upstairs y x n * swapCharge x y n := by
  have h : normal x y n = normal y x n := by unfold normal; ring
  rw [upstairs,upstairs,h,mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc,one_mul,
    mul_smul_comm,smul_mul_assoc,sq,sq,← mul_assoc,swap_blade,mul_assoc,swap_blade,mul_assoc]

theorem swap_power (x y : ℝ) (n k : ℕ) :
    swapCharge x y n * upstairs x y n ^ k = upstairs y x n ^ k * swapCharge x y n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,pow_succ,← mul_assoc,ih,mul_assoc,swap_step,← mul_assoc]

def free (x y : ℝ) (n k : ℕ) := iterate x y (fun _ : Config n => (1:ℝ)) k
def sumFree (x y : ℝ) (n k : ℕ) := ∑ v, free x y n k v
def pinned (x y : ℝ) (n k : ℕ) := ∑ i, iterate x y (singles n) k (point i)

theorem swap_vacuum (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    swapCharge x y n *ᵥ dress (fun _ : Config n => 1) =
      (2:ℂ)^(n+2) • (((2*y:ℝ):ℂ) • dress (singles n)) := by
  rw [← vacuum_dual,swapCharge,← mulVec_mulVec,
    mulVec_mulVec _ (dual (n+3)) (dual (n+3)),dual_square,smul_mulVec,
    one_mulVec,mulVec_smul,blade_vacuum hy hx]
  rfl

theorem swap_paths (hx : 0 ≤ x) (hy : 0 ≤ y) (n k : ℕ) :
    swapCharge x y n *ᵥ dress (free x y n k) =
      (2:ℂ)^(n+2) • (((2*y:ℝ):ℂ) • dress (iterate y x (singles n) k)) := by
  rw [free,← iterate_dress hx hy,mulVec_mulVec,swap_power,← mulVec_mulVec,swap_vacuum hx hy,
    mulVec_smul,mulVec_smul,iterate_dress hy hx]

theorem bridge (hx : 0 ≤ x) (hy : 0 ≤ y) (n k : ℕ) :
    (dual (n+3) *ᵥ (blade x y n ^ 2 *ᵥ dress (free x y n k))) (vac n) =
      ((4 * 2^(n+2) * (x*y*pinned y x n k) : ℝ):ℂ) := by
  have he : dual (n+3) * blade x y n ^ 2 = blade y x n * swapCharge x y n := by
    rw [sq,← mul_assoc,blade_dual]
    exact swap_blade x y n
  rw [mulVec_mulVec,he,← mulVec_mulVec,swap_paths hx hy,mulVec_smul,mulVec_smul,
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,blade_row hy hx,pinned]
  push_cast
  ring

end
end Theory.KitaevPauli.Ring.Duo
