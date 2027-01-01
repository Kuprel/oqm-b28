import SaddlePhase

/-!
# Second order correction for the projection onto the leading mode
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

def quad (X Y Z : Matrix ι ι ℂ) (z : ℂ) := X + z • Y + z^2 • Z

def Jet (P A X Y Z : Matrix ι ι ℂ) (a b : ℂ) : Prop :=
  P * X = X ∧ P * Y + A * X = Y + a • X ∧
    P * Z + A * Y = Z + a • Y + b • X

theorem correction {P A X Y Z : Matrix ι ι ℂ} {a b : ℂ} (h : Jet P A X Y Z a b)
    (z w : ℂ) :
    (P + z • A) * quad X Y Z z - w • quad X Y Z z =
      (1+a*z+b*z^2-w) • quad X Y Z z +
      z^3 • (A * Z - a • Z - b • Y - (b*z) • Z) := by
  obtain ⟨h1,h2,h3⟩ := h
  rw [add_comm (P * Y)] at h2
  rw [add_comm (P * Z)] at h3
  have he := eq_sub_of_add_eq h2
  have hf := eq_sub_of_add_eq h3
  simp only [quad,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,h1,he,hf]
  module

omit [Fintype ι] [DecidableEq ι] in
theorem quad_limit {L : ℕ → ℕ} (hl : Tendsto L atTop atTop) (x : ℂ)
    {X Y Z : ℕ → Matrix ι ι ℂ} {P Q R : Matrix ι ι ℂ}
    (h1 : Tendsto X atTop (𝓝 P)) (h2 : Tendsto Y atTop (𝓝 Q))
    (h3 : Tendsto Z atTop (𝓝 R)) :
    Tendsto (fun k => quad (X k) (Y k) (Z k) (jump x (L k))) atTop (𝓝 P) := by
  have hu := jump_limit hl x
  simpa [quad] using (h1.add (hu.smul h2)).add ((hu.pow 2).smul h3)

theorem small_error {L : ℕ → ℕ} (hl : Tendsto L atTop atTop) (x : ℂ)
    {P A X Y Z : ℕ → Matrix ι ι ℂ} {S U V F : Matrix ι ι ℂ}
    {a b : ℕ → ℂ} {p q : ℂ}
    (ha : Tendsto a atTop (𝓝 p)) (hb : Tendsto b atTop (𝓝 q))
    (hA : Tendsto A atTop (𝓝 F))
    (h1 : Tendsto X atTop (𝓝 S)) (h2 : Tendsto Y atTop (𝓝 U))
    (h3 : Tendsto Z atTop (𝓝 V))
    (hh : ∀ᶠ k in atTop, Jet (P k) (A k) (X k) (Y k) (Z k) (a k) (b k)) :
    Tendsto (fun k => (L k:ℂ) • ((P k + jump x (L k) • A k) *
      quad (X k) (Y k) (Z k) (jump x (L k)) -
      factor x (a k) (drift x p q) (L k) • quad (X k) (Y k) (Z k) (jump x (L k))))
      atTop (𝓝 0) := by
  have he := (residual hl ha hb x).smul (quad_limit hl x h1 h2 h3)
  have hj := jump_limit hl x
  have hm := (((hA.mul h3).sub (ha.smul h3)).sub (hb.smul h2)).sub ((hb.mul hj).smul h3)
  have hz : Tendsto (fun k => (L k:ℂ)*jump x (L k)^3) atTop (𝓝 0) := by
    have hz := (jump_square hl x).mul hj
    simp only [mul_zero] at hz
    exact hz.congr' (Eventually.of_forall fun i => by ring)
  have ht := he.add (hz.smul hm)
  rw [zero_smul,zero_smul,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hh] with k hk
  rw [correction hk,smul_add,smul_smul,smul_smul]

end
end Theory.KitaevCut.Saddle
