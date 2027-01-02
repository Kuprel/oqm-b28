import TrialSound

/-!
A fixed pair of transition matrices supports a quadratic upper bound
for the density. Two endpoint potentials suffice for a whole segment.
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Trial.Crown
open Matrix KitaevLimit Set
noncomputable section
set_option maxHeartbeats 2800000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A B U V : Sq ι} {a b l r x : ℝ}

/-- Each quadratic has constant term one half, fixed by the linear Majoranas. -/
def cap (a b x : ℝ) := 1/2 + a*x + b*x^2

/-- Multiply the trial inequality by the coupling. The result is affine
in the coupling and the scaled potential. -/
def slack (A B : Sq ι) (a b x : ℝ) (V : Sq ι) :=
  let J := swap A B (swap A B 1)
  (2*a+4+(2*b-4)*x) • (1 : Sq ι) - (4*(1-x)) • (Bᵀ*B) +
    (4*x) • (Bᵀ*J*B) + (2*(1-2*x)) • J + V - (Aᵀ*V*A+Bᵀ*V*B)

theorem scale {e δ : ℝ} (h : 1 - x = x*(1+e)) (d : x^2/2*δ = cap a b x)
    (hx : 0 < x) :
    slack A B a b x (x • U) = x • Ink.difference e δ A B U := by
  have t : x*e = 1-2*x := by linarith only [h]
  have k : 2*a+4+(2*b-4)*x = x*(δ-e^2) := by
    apply mul_left_cancel₀ hx.ne'
    unfold cap at d
    linear_combination -2*d + (x*e+(1-2*x))*t
  simp only [slack, Ink.difference, k, Matrix.smul_mul, Matrix.mul_smul, smul_add,
    smul_sub, smul_smul]
  rw [← t, h]
  module

structure Support (A B : Sq ι) (a b x : ℝ) : Prop where
  gram : ∀ y : ι → ℝ, 0 ≤ y ⬝ᵥ ((1 - Aᵀ*A - Bᵀ*B) *ᵥ y)
  cert : ∃ V, (∀ y, y ⬝ᵥ (V *ᵥ y) ≤ 0) ∧
    ∀ y, 0 ≤ y ⬝ᵥ slack A B a b x V *ᵥ y

theorem blend (t : ℝ) (h : (1-t)*l+t*r=x) :
    slack A B a b x ((1-t) • U + t • V) =
      (1-t) • slack A B a b l U + t • slack A B a b r V := by
  rw [← h]
  simp only [slack, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]
  module

theorem Support.interpolate (L : Support A B a b l) (R : Support A B a b r)
    (hr : l < r) (hx : x ∈ Icc l r) : Support A B a b x := by
  let t := (x-l)/(r-l)
  have d : 0 < r-l := sub_pos.mpr hr
  have t₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) d.le
  have t₁ : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one d).mpr (sub_le_sub_right hx.2 l))
  have k : (1-t)*l+t*r=x := by unfold t; field_simp; ring
  obtain ⟨U,u,s⟩ := L.cert
  obtain ⟨V,v,z⟩ := R.cert
  refine ⟨L.gram, (1-t) • U + t • V, fun y => ?_, fun y => ?_⟩
  · rw [add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos t₁ (u y))
      (mul_nonpos_of_nonneg_of_nonpos t₀ (v y))
  · rw [blend t k, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg t₁ (s y)) (mul_nonneg t₀ (z y))

theorem Support.density [Nonempty ι] (M : Support A B a b x) (hx : 0 < x) (hx' : x < 1/2) :
    densityE x ≤ cap a b x := by
  let e := (1-2*x)/x
  let δ := 2*cap a b x/x^2
  have d : x^2/2*δ = cap a b x := by unfold δ; field_simp
  have h : 1-x = x*(1+e) := by unfold e; field_simp; ring
  obtain ⟨V,v,z⟩ := M.cert
  let U := x⁻¹ • V
  have hU : x • U = V := smul_inv_smul₀ hx.ne' V
  rw [← d]
  refine variational (e := e) (U := U)
    (div_pos (by linarith only [hx']) hx) hx hx' h M.gram ?_ ?_
  · intro y
    rw [show U = x⁻¹ • V by rfl,smul_mulVec,dotProduct_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (v y)
  · intro y
    apply sub_nonneg.mp
    rw [← Ink.calc_diff]
    have p := z y
    rw [← hU, scale h d hx, smul_mulVec, dotProduct_smul,smul_eq_mul] at p
    exact nonneg_of_mul_nonneg_right p hx

theorem endpoint (p q : Ink) (n : ℕ) {i j z : ℤ} (small : n ≤ 1024)
    (hx : 0 < x) (h : 1 - x = x*(1+(i : ℝ)/j))
    (d : x^2/2*((z:ℝ)/2^106) = cap a b x)
    (c : Ink.Checked p q n i j z) (f : Ink.Checked q p n i j z) :
    Support (Ink.even p q n) (Ink.odd p q n) a b x := by
  rw [← show (Ink.D : ℝ) = 2^106 by exact_mod_cast (show Ink.D = 2^106 by decide +kernel)] at d
  refine ⟨fun y => ?_, x • Ink.potential p q n, fun y => ?_, fun y => ?_⟩
  · rw [Ink.both, Ink.double]
    exact add_nonneg (c.gram _) (f.gram _)
  · rw [smul_mulVec,dotProduct_smul,smul_eq_mul,Ink.potential,Ink.double]
    exact mul_nonpos_of_nonneg_of_nonpos hx.le (add_nonpos (p.neg n small _) (q.neg n small _))
  · rw [scale h d hx, smul_mulVec,dotProduct_smul,smul_eq_mul,Ink.combine,Ink.double]
    exact mul_nonneg hx.le (add_nonneg (c.residual _) (f.residual _))

end
end Theory.KitaevCut.Trial.Crown
