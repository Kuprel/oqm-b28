import SaddleTail

/-!
# Exterior products and cancellation on a rank one limit
-/

set_option autoImplicit false
set_option maxHeartbeats 260000
namespace Theory.KitaevCut.Saddle
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {x y w d g M : ℝ} {l : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {u v : Vec n} {θ : ℝ}

def wedge (x y : ι → ℂ) := vecMulVec x y - vecMulVec y x

omit [DecidableEq ι] [Fintype ι] in
theorem wedge_scale (x y : ι → ℂ) (a : ℂ) :
    wedge (a • x) (a • y) = a^2 • wedge x y := by
  rw [wedge,wedge,smul_vecMulVec,vecMulVec_smul,smul_vecMulVec,vecMulVec_smul,
    smul_smul,smul_smul,sq,smul_sub]

omit [DecidableEq ι] [Fintype ι] in
theorem wedge_add (x y z : ι → ℂ) : wedge x (y+z) = wedge x y + wedge x z := by
  rw [wedge,wedge,wedge,vecMulVec_add,add_vecMulVec]
  abel

omit [DecidableEq ι] in
theorem push_wedge (U : Matrix ι ι ℂ) (x y : ι → ℂ) :
    push U (wedge x y) = wedge (U *ᵥ x) (U *ᵥ y) := by
  simp only [push,wedge,mul_sub,sub_mul,mul_vecMulVec,vecMulVec_mul,vecMul_transpose]

omit [DecidableEq ι] in
theorem push_line (a : ι → ℂ) (x y : ι → ℂ) :
    push (vecMulVec a a) (wedge x y) = 0 := by
  have h (v : ι → ℂ) : vecMulVec a a *ᵥ v = (a ⬝ᵥ v) • a := by
    funext i
    simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [push_wedge,h,h,wedge,smul_vecMulVec,smul_vecMulVec,vecMulVec_smul,vecMulVec_smul,
    smul_smul,smul_smul,mul_comm,sub_self]

theorem base_kills (n : ℕ) (t : ℝ) (x y : CVec n) :
    push (base n t) (wedge x y) = 0 := by
  have h : base n t = vecMulVec (fun i => (mode n t i:ℂ)) (fun i => (mode n t i:ℂ)) := by
    ext i j
    exact Complex.ofReal_mul _ _
  rw [h,push_line]

omit [DecidableEq ι] [Fintype ι] in
theorem wedge_limit {x y : ℕ → ι → ℂ} {a b : ι → ℂ}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun j => wedge (x j) (y j)) atTop (𝓝 (wedge a b)) := by
  have h : Continuous (fun p : (ι → ℂ) × (ι → ℂ) => wedge p.1 p.2) :=
    (continuous_fst.matrix_vecMulVec continuous_snd).sub
      (continuous_snd.matrix_vecMulVec continuous_fst)
  have H := (h.tendsto (a,b)).comp (hx.prodMk_nhds hy)
  exact H

omit [DecidableEq ι] in
theorem act_limit {U : ℕ → Matrix ι ι ℂ} {V : Matrix ι ι ℂ}
    {x : ℕ → ι → ℂ} {v : ι → ℂ}
    (hU : Tendsto U atTop (𝓝 V)) (hx : Tendsto x atTop (𝓝 v)) :
    Tendsto (fun j => U j *ᵥ x j) atTop (𝓝 (V *ᵥ v)) := by
  have h : Continuous (fun p : Matrix ι ι ℂ × (ι → ℂ) => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have H := (h.tendsto (V,v)).comp (hU.prodMk_nhds hx)
  exact H

end
end Theory.KitaevCut.Saddle
