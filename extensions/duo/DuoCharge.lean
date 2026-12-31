import DuoReflect
import DuoFlux

/-!
# Varying the two directions independently
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Duo
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

def scale (x y : ℝ) := 2+x+y
def mid (x y : ℝ) := (scale x y)⁻¹

theorem mid_mem (hx : 0 ≤ x) (hy : 0 ≤ y) : mid x y ∈ Ioc (0:ℝ) (1/2) := by
  have h : 0 < scale x y := by unfold scale; positivity
  refine ⟨inv_pos.mpr h,?_⟩
  rw [mid,inv_eq_one_div,div_le_div_iff₀ h (by norm_num)]
  unfold scale
  linarith

theorem mid_scale (hx : 0 ≤ x) (hy : 0 ≤ y) : scale x y * mid x y = 1 :=
  mul_inv_cancel₀ (by unfold scale; positivity)

theorem mid_parameter (hx : 0 ≤ x) (hy : 0 ≤ y) : parameter (mid x y) = (x+y)/2 := by
  rw [parameter,div_eq_iff (by have := (mid_mem hx hy).1; positivity)]
  have h := mid_scale hx hy
  unfold scale at h
  linarith

def blade (x y : ℝ) (n : ℕ) : Register (n+3) :=
  ((scale x y:ℝ):ℂ) • charge (n+3) (mid x y) + ((x-y:ℝ):ℂ) • skew (n+3)

theorem blade_star (x y : ℝ) (n : ℕ) : (blade x y n)ᴴ = blade y x n := by
  have he : scale x y = scale y x := by unfold scale; ring
  simp only [blade,mid,he,conjTranspose_add,conjTranspose_smul,charge_herm (by omega : 2 ≤ n+3),
    skew_star,Complex.star_def,Complex.conj_ofReal,smul_neg,← neg_smul,← Complex.ofReal_neg,neg_sub]

theorem blade_dual (x y : ℝ) (n : ℕ) :
    dual (n+3) * blade x y n = blade y x n * dual (n+3) := by
  have he : scale x y = scale y x := by unfold scale; ring
  rw [blade,blade,mid,mid,he,mul_add,add_mul,mul_smul_comm,mul_smul_comm,← commutes (by omega),
    twist_anti,smul_neg,← neg_smul,← Complex.ofReal_neg,neg_sub,smul_mul_assoc,smul_mul_assoc]

theorem blade_sq (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    blade x y n ^ 2 =
    ((scale x y:ℝ):ℂ)^2 • charge (n+3) (mid x y)^2 -
      ((2*(x-y) : ℝ):ℂ) • flux (n+3) -
      (((x-y)^2 * ((n+3:ℕ):ℝ) : ℝ):ℂ) • (1 : Register (n+3)) := by
  let l := (scale x y:ℂ)
  let r := ((x-y:ℝ):ℂ)
  let Q := charge (n+3) (mid x y)
  let S := skew (n+3)
  have hl : l * (mid x y:ℂ) = 1 := by unfold l; exact_mod_cast mid_scale hx hy
  have hc := skew_cross (mid x y) (n+3)
  have hr : l*r*(-(2*(mid x y:ℂ))) = -(2*r) := by linear_combination -2*r*hl
  calc
    _ = l^2 • Q^2 + (l*r) • (Q*S+S*Q) + r^2 • (S*S) := by
      change (l • Q + r • S)^2 = _
      rw [sq,add_mul,mul_add,mul_add]
      simp only [smul_mul_assoc,mul_smul_comm,smul_smul,smul_add,sq]
      module
    _ = _ := by
      unfold Q S
      rw [hc,skew_sq,smul_smul,hr,smul_smul]
      unfold l r
      push_cast
      module

end
end Theory.KitaevPauli.Ring.Duo
