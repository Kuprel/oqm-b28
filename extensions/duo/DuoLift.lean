import DuoCharge

/-!
# Lifting the walk with a separate weight for each orientation
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Duo
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

def normal (x y : ℝ) (n : ℕ) := ((n+3:ℕ):ℝ)*(1+x)*(1+y)

def upstairs (x y : ℝ) (n : ℕ) : Register (n+3) :=
  (normal x y n : ℂ) • 1 - (1/4:ℂ) • blade x y n ^ 2

def forward (x y : ℝ) (v : Config n → ℝ) : Config n → ℝ :=
  kernel ((x+y)/2) n *ᵥ v + ((x-y)/2) • current v

theorem upstairs_eq (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    upstairs x y n = step (mid x y) n + (((x-y)/2:ℝ):ℂ) • flux (n+3) := by
  have h : (-((2 * (mid x y)^2:ℝ):ℂ))⁻¹ = -((scale x y:ℂ)^2/2) := by
    rw [mid]
    push_cast
    rw [inv_neg, mul_inv, inv_pow, inv_inv]
    ring
  rw [upstairs,blade_sq hx hy,step,h,shift,hamiltonian,normal]
  push_cast
  unfold scale
  module

theorem forward_dress (hx : 0 ≤ x) (hy : 0 ≤ y) (v : Config n → ℝ) :
    upstairs x y n *ᵥ dress v = dress (forward x y v) := by
  rw [upstairs_eq hx hy,add_mulVec,smul_mulVec,step_dress (mid_mem hx hy),
    mid_parameter hx hy,flux_dress,forward]
  funext w
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,dress]
  split <;> push_cast <;> ring

noncomputable def iterate (x y : ℝ) (v : Config n → ℝ) : ℕ → Config n → ℝ
  | 0 => v
  | k+1 => forward x y (iterate x y v k)

theorem iterate_dress (hx : 0 ≤ x) (hy : 0 ≤ y) (v : Config n → ℝ) (k : ℕ) :
    upstairs x y n ^ k *ᵥ dress v = dress (iterate x y v k) := by
  induction k with
  | zero => rw [pow_zero,one_mulVec,iterate]
  | succ k ih => rw [pow_succ',← mulVec_mulVec,ih,forward_dress hx hy,iterate]

end
end Theory.KitaevPauli.Ring.Duo
