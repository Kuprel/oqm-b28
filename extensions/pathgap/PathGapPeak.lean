import SurvivalCrossing
import SurfaceRing

/-!
# Concentration for a single monomial in the Bernstein basis

Multiplication by a Gaussian correction leaves a function with the
same mode. This gives a uniform estimate, including the two endpoints.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.PathGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l rN : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def profile (j l : ℕ) (x : ℝ) := x^j * (1-x)^l

def tilted (j l : ℕ) (p x : ℝ) :=
  profile j l x * exp (2*((j:ℝ)+l)*(x-p)^2)

theorem profile_nonneg (j l : ℕ) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ profile j l x :=
  mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)

theorem power_id (x : ℝ) (j : ℕ) : x * (j*x^(j-1)) = j*x^j := by
  cases j with
  | zero => simp
  | succ j => rw [Nat.add_sub_cancel,pow_succ]; ring

theorem profile_slope (j l : ℕ) (x : ℝ) :
    x*(1-x) * deriv (profile j l) x = profile j l x * (j-((j:ℝ)+l)*x) := by
  have hd := ((hasDerivAt_id' x).pow j).mul (((hasDerivAt_id' x).const_sub 1).pow l)
  have hd' : HasDerivAt (profile j l)
      (j*x^(j-1)*1*(1-x)^l + x^j*(l*(1-x)^(l-1)*(-1))) x := hd
  rw [hd'.deriv,profile]
  linear_combination (1-x)*(1-x)^l * power_id x j - x*x^j * power_id (1-x) l

theorem profile_diff (j l : ℕ) : Differentiable ℝ (profile j l) := by
  unfold profile
  fun_prop

theorem tilted_diff (j l : ℕ) (p : ℝ) : Differentiable ℝ (tilted j l p) := by
  unfold tilted profile
  fun_prop

theorem tilted_slope (hp : ((j:ℝ)+l)*p = j) (x : ℝ) :
    x*(1-x) * deriv (tilted j l p) x =
      tilted j l p x * ((j:ℝ)+l) * (p-x) * (1-2*x)^2 := by
  have hd := (profile_diff j l x).hasDerivAt.mul
    (((((hasDerivAt_id' x).sub_const p).pow 2).const_mul (2*((j:ℝ)+l))).exp)
  rw [show deriv (tilted j l p) x = _ from hd.deriv,tilted]
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  linear_combination exp (2*((j:ℝ)+l)*(x-p)^2) * profile_slope j l x -
    (profile j l x * exp (2*((j:ℝ)+l)*(x-p)^2)) * hp

theorem peak (hp : ((j:ℝ)+l)*p = j) (h0 : p ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) :
    profile j l x * exp (2*((j:ℝ)+l)*(x-p)^2) ≤ profile j l p := by
  have hn (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ tilted j l p t :=
    mul_nonneg (profile_nonneg j l ht) (exp_nonneg _)
  suffices tilted j l p x ≤ tilted j l p p by simpa [tilted] using this
  have d := tilted_diff j l p
  rcases le_total x p with hl|hr
  · have hm : MonotoneOn (tilted j l p) (Icc 0 p) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) d.continuous.continuousOn
        d.differentiableOn
      rw [interior_Icc]
      intro t ht
      have h1 := ht.2.trans_le h0.2
      apply nonneg_of_mul_nonneg_right _ (mul_pos ht.1 (sub_pos.mpr h1))
      rw [tilted_slope hp]
      exact mul_nonneg (mul_nonneg (mul_nonneg (hn t ⟨ht.1.le,h1.le⟩)
        (by positivity)) (sub_nonneg.mpr ht.2.le)) (sq_nonneg _)
    exact hm ⟨hx.1,hl⟩ ⟨h0.1,le_rfl⟩ hl
  have hm : AntitoneOn (tilted j l p) (Icc p 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) d.continuous.continuousOn
      d.differentiableOn
    rw [interior_Icc]
    intro t ht
    have h1 := h0.1.trans_lt ht.1
    apply nonpos_of_mul_nonpos_right _ (mul_pos h1 (sub_pos.mpr ht.2))
    rw [tilted_slope hp]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hn t ⟨h1.le,ht.2.le⟩) (by positivity)) (sub_nonpos.mpr ht.1.le))
        (sq_nonneg _)
  exact hm ⟨le_rfl,h0.2⟩ ⟨hr,hx.2⟩ hr

end
end Theory.KitaevPauli.Ring.PathGap
