import GreenRing

/-!
# A concave part of the ring energy

Set α = 1/(2+t). Subtracting the scalar Nt² from 2H/α² leaves
an affine matrix pencil. Its minimum eigenvalue satisfies the
three-point inequality used in the finite interval tests.
-/

set_option autoImplicit false
namespace Theory.KitaevPauli.Ring.Slope
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Green
open Qubit (σz)
open scoped Fin.CommRing ComplexOrder MatrixOrder
noncomputable section

variable {x y z : ℝ} {n : ℕ}

def parameter (t : ℝ) := 1/(2+t)
def count (n : ℕ) : ℝ := n+3
def value (n : ℕ) (t : ℝ) := scaled (parameter t) n
def cost (n : ℕ) (t : ℝ) := value n t - count n*t^2

def pencil (n : ℕ) (t : ℝ) : Register (n+3) :=
  (2 / (parameter t)^2) • hamiltonian (n+3) (parameter t) -
    (count n*t^2) • (1 : Register (n+3))

theorem parameter_mem (hx : 0 < x) : parameter x ∈ Ioo (0:ℝ) (1/2) :=
  ⟨by unfold parameter; positivity, one_div_lt_one_div_of_lt (by norm_num) (by linarith)⟩

theorem attained (n : ℕ) (t : ℝ) : Bottom (pencil n t) (cost n t) := by
  obtain ⟨hl, w, hw, he⟩ := ring_ground (parameter t) n
  rw [Complex.coe_smul] at hl he
  refine ⟨?_, w, hw, ?_⟩
  · rw [pencil, cost, value, scaled, Complex.coe_smul, sub_smul, mul_smul _ (ringE _ _)]
    have hf := hl.smul (show 0 ≤ 2/(parameter t)^2 by positivity)
    rw [smul_sub] at hf
    rw [sub_sub_sub_cancel_right]
    exact hf
  · rw [pencil, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, he, cost,
      value, scaled, Complex.coe_smul, sub_smul, mul_smul _ (ringE _ _)]

def localOp {N : ℕ} [NeZero N] (j : Fin N) (t : ℝ) : Register N :=
  let Z := onSite j σz
  let U := bondReflection (j+1)
  (2+2*t) • (1 : Register N) + (2+2*t) • (Z-U) - (2:ℝ) • (Z*U)

theorem local_eq {N : ℕ} [NeZero N] (j : Fin N) (hx : 0 < x) :
    (2 / (parameter x)^2) • spinTerm j (parameter x) - x^2 • (1 : Register N) =
      localOp j x := by
  have h : parameter x ≠ 0 := (parameter_mem hx).1.ne'
  have h₁ : 2 / (parameter x)^2 * (((1-parameter x)^2+(parameter x)^2)/2) =
      2+2*x+x^2 := by
    unfold parameter
    field_simp
    ring
  have h₂ : 2 / (parameter x)^2 * (parameter x*(1-parameter x)) = 2+2*x := by
    unfold parameter
    field_simp
    ring
  have h₃ : 2 / (parameter x)^2 * (parameter x)^2 = 2 := by field_simp
  simp only [spinTerm, localOp, smul_sub, smul_add, smul_smul, h₁, h₂, h₃]
  module

theorem pencil_eq (n : ℕ) (hx : 0 < x) :
    pencil n x = ∑ j : Fin (n+3), localOp j x := by
  rw [pencil, ← spinSum_eq (by omega), spinSum, Finset.smul_sum]
  simp_rw [← local_eq _ hx]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_add, Nat.cast_ofNat, count]

theorem affine (n : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (z-x) • pencil n y = (z-y) • pencil n x + (y-x) • pencil n z := by
  rw [pencil_eq n hx, pencil_eq n hy, pencil_eq n hz, Finset.smul_sum, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [localOp]
  module

theorem three (n : ℕ) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) :
    (z-y)*cost n x + (y-x)*cost n z ≤ (z-x)*cost n y := by
  have hy := hx.trans_le hxy
  have hz := hy.trans_le hyz
  have h₁ := (attained n x).1
  have h₂ := (attained n z).1
  rw [Complex.coe_smul] at h₁ h₂
  have h := (h₁.smul (sub_nonneg.mpr hyz)).add (h₂.smul (sub_nonneg.mpr hxy))
  obtain ⟨w, hw, he⟩ := (attained n y).2
  apply eigen_ge (H := (z-x) • pencil n y) _ hw
  · rw [smul_mulVec, he, Complex.coe_smul, Complex.coe_smul, mul_smul]
  · rw [affine n hx hy hz, Complex.coe_smul, add_smul, mul_smul, mul_smul]
    rw [smul_sub, smul_sub] at h
    convert h using 1
    abel

end
end Theory.KitaevPauli.Ring.Slope
