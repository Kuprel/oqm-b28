import RenewalQuadratic

/-!
# The residual on an affine path

The charge and the equation at fixed input are affine in the parameter.
Along an affine family of inputs the residual has degree at most three.
The identity is coefficientwise and requires no differentiation in a
weighted space.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Machine
noncomputable section

theorem charge_affine (e t : ℝ) (f : Series) :
    charge (e+t) f = charge e f + t • (charge 1 f - charge 0 f) := by
  funext w
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  induction w generalizing f with
  | nil => simp [charge]
  | cons i w ih =>
    cases i <;> rw [charge, charge, charge, charge, ih] <;> ring

theorem affine (e t : ℝ) (f : Series) :
    G (e+t) f = G e f + t • (G 1 f - G 0 f) := by
  have ha (g h : Series) : stripRight (g+h) = stripRight g + stripRight h := rfl
  have hs (s : ℝ) (g : Series) : stripRight (s • g) = s • stripRight g := rfl
  simp only [G,equation,plus,charge_affine,rightRun,ha,hs,add_mul,smul_mul]
  module

theorem bil_scale (e t : ℝ) (F : Series) :
    bil e (t • F) (t • F) = (t^2) • bil e F F := by
  simp only [bil, left_smul, right_smul, smul_mul, mul_smul]
  module

variable {W F : Series} {r : ℝ}

theorem quadratic (hr : 1 < r) (hw : Weighted r W) (hf : Weighted r F) (e t : ℝ) :
    G e (W+t • F) = G e W + t • derivG e W F + (t^2) • bil e F F := by
  rw [taylor e (hw.decay hr) ((hf.smul t).decay hr),derivG_smul,bil_scale]

def Cubic (f : ℝ → Series) : Prop :=
  ∃ a b c d : Series, ∀ t, f t = a + t • b + (t^2) • c + (t^3) • d

theorem residual_cubic (hr : 1 < r) (hw : Weighted r W) (hf : Weighted r F) (e : ℝ) :
    Cubic (fun t => G (e+t) (W+t • F)) := by
  refine ⟨G e W, derivG e W F + (G 1 W-G 0 W), bil e F F +
    (derivG 1 W F-derivG 0 W F), bil 1 F F - bil 0 F F, fun t => ?_⟩
  simp only [affine e t, quadratic hr hw hf]
  module

theorem Cubic.reparam {f : ℝ → Series} (h : Cubic f) (p q : ℝ) :
    Cubic (fun t => f (p+q*t)) := by
  obtain ⟨a,b,c,d,h⟩ := h
  refine ⟨a + p • b + (p^2) • c + (p^3) • d,
    q • b + (2*p*q) • c + (3*p^2*q) • d,
    (q^2) • c + (3*p*q^2) • d, (q^3) • d, fun t => ?_⟩
  simp only [h]
  module

end
end Theory.KitaevCut.Renewal.Machine
