import SaddleInverse

/-!
# Real coefficients for the centered expansion
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Saddle
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {x y w d g M : ℝ} {l : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {P X A : Matrix ι ι ℝ} {u : ι → ℝ}

def castC : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix

theorem castC_smul (a : ℝ) (A : Matrix ι ι ℝ) : castC (a • A) = (a:ℂ) • castC A := by
  ext i j
  exact Complex.ofReal_mul _ _

theorem castC_continuous : Continuous (castC (ι:=ι)) :=
  continuous_pi fun i => continuous_pi fun j =>
    Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))

def ray (u : ι → ℝ) (A : Matrix ι ι ℝ) := u ⬝ᵥ A *ᵥ u

def first (P A X : Matrix ι ι ℝ) (a : ℝ) :=
  (shift P X)⁻¹ * (A * X - a • X)

def second (P A X Y : Matrix ι ι ℝ) (a b : ℝ) :=
  (shift P X)⁻¹ * (A * Y - a • Y - b • X)

omit [DecidableEq ι] in
theorem squeeze_eq (h : X = vecMulVec u u) (A : Matrix ι ι ℝ) :
    X * (A * X) = ray u A • X := by
  rw [h,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul,ray]

theorem jet_eq (hu : X = vecMulVec u u) (hpx : P * X = X) (hx : X * P = X)
    (hi : X * X = X) (hd : IsUnit (shift P X).det)
    {Y Z : Matrix ι ι ℝ} (ha : a = ray u A) (hy : Y = first P A X a)
    (hb : b = ray u (A * Y)) (hz : Z = second P A X Y a b) :
    Jet (castC P) (castC A) (castC X) (castC Y) (castC Z) a b := by
  have hq : X * (A * X - a • X) = 0 := by
    rw [mul_sub,squeeze_eq hu,Matrix.mul_smul,hi,ha,sub_self]
  obtain ⟨h1,h2⟩ := solve_shift hx hi hd hq
  change X * first P A X a = 0 at h1
  rw [← hy] at h1
  change P * first P A X a + _ = first P A X a at h2
  rw [← hy,← add_sub_assoc,sub_eq_iff_eq_add] at h2
  have h3 : Y * X = Y := by
    rw [hy,first,mul_assoc,sub_mul,mul_assoc,hi,Matrix.smul_mul,hi]
  have h4 : X * (A * Y - a • Y - b • X) = 0 := by
    have hh := squeeze_eq hu (A * Y)
    rw [mul_assoc A,h3,← hb] at hh
    rw [mul_sub,mul_sub,hh,Matrix.mul_smul,h1,smul_zero,sub_zero,Matrix.mul_smul,hi,sub_self]
  have h5 := (solve_shift hx hi hd h4).2
  change P * second P A X Y a b + _ = second P A X Y a b at h5
  rw [← hz,← add_sub_assoc,← add_sub_assoc,sub_eq_iff_eq_add,
    sub_eq_iff_eq_add,add_right_comm] at h5
  refine ⟨?_,?_,?_⟩
  · rw [← map_mul,hpx]
  · simpa only [map_mul,map_add,castC_smul] using congrArg castC h2
  · simpa only [map_mul,map_add,castC_smul] using congrArg castC h5

end
end Theory.KitaevCut.Saddle
