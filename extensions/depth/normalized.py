"""Specialize the base proof using the norm of the indicator vector."""
from extensions.count import check as prior


def core():
    src = prior.generate.base().replace("import Kitaev.Cut.Base", "import Normalization")
    src = prior.replace(src, "theorem base_count ", "theorem normalized_base ")
    src = prior.replace(src, "≤ (m₁ * f i₁ y)", "≤ 36/25 * (m₁ * f i₁ y)")
    src = prior.replace(src, "1 ≤ a x*n → a x ≤ 1 → ", "")
    src = prior.replace(src, "    {ψ : X → ℝ}", """    (reserve : ∀ x : X, 11/25*(m₁*f i₁ (a x))^2*(4*(a x*n)+ρ) ≤
      (m₂*g i₂ (a x))^2*(n:ℝ)^2)
    {ψ : X → ℝ}""")
    i = src.index("    have t0 :", src.index("    have u0'"))
    j = src.index("  have gl :=", i)
    return src[:i] + """    have hd : |a x*n-a x'*n| ≤ ρ := by
      rw [← an, ← an, ← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans (few k x)
    have t := normalization_gain NR (a0 x) (a0 x') hd (mul_nonneg hm₁ (f0 _))
      (mul_nonneg hm₁ (f0 _)) u0 u0' (reserve x) (reserve x')
    have r := indicator_bound (fun i => h01 i x) (fun i => h01 i x') (s0 _) (s0 _) u0 u0'
      (by rw [an]; exact e2 x) (by rw [an]; exact e2 x')
    rw [← an, ← an] at t
    simp only [dist, w, Fintype.sum_option, Option.elim, var]
    linarith only [e, t, r]
""" + src[j:]


def slope():
    """Retain the denominator in the Lipschitz estimate from Ramp0."""
    src = (prior.SOURCE / "Ramp0.lean").read_text()
    part = src[src.index("theorem f2 "):src.index("  rw [e, div_le_iff₀", src.index("theorem f2 "))]
    part = part.replace("theorem f2 ", "theorem sharp_f2 (P : Par) ")
    part = part.replace("2*P.l^2 *", "(2*P.l^2/(1+P.x₁^2)^2) *")
    return """import Kitaev.Cut.Ramp0
set_option autoImplicit false
namespace Theory.KitaevCut.Ramp0.Par
open Finset
""" + part + """  have h (x : ℝ) : 1+P.x₁^2 ≤ 1+P.X x^2 :=
    add_le_add_right (pow_le_pow_left₀ P.x0 (P.X_ge x) 2) _
  have low : (1+P.x₁^2)^2 ≤ (1+P.X y^2)*(1+P.X z^2) := by
    rw [pow_two]
    exact mul_le_mul (h y) (h z) (by positivity) (by positivity)
  rw [e, div_mul_eq_mul_div, mul_assoc (2:ℝ)]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ 2 by norm_num)) (by positivity)
    low

end Theory.KitaevCut.Ramp0.Par
"""


def scales(src):
    """Use the same angle and reduce the amplitude of the first envelope."""
    return (src.replace("2*S.P.l^2", "(2*S.P.l^2/(1+S.P.x₁^2)^2)")
            .replace("(2*S.P.l)", "(5/3*S.P.l)")
            .replace("(2*S.P.l*S.P.f", "(5/3*S.P.l*S.P.f"))


def rows():
    src = (prior.HERE / "CountRows.lean").read_text()
    src = src[src.index("set_option"):]
    src = "import CountRows\nimport DepthSlope\n\n" + src[:src.index("def uq")] + src[src.index("namespace Spec"):]
    src = src.replace("Spec", "DepthSpec")
    src = scales(src)
    src = src.replace("2*S.l^2", "(2*S.l^2/(1+(S.l*S.shift)^2)^2)")
    src = src.replace("(2*S.l)^2", "(5/3*S.l)^2").replace("4*S.l^2", "(5/3*S.l)^2")
    src = src.replace("[factor, rho, P]", "[factor, rho, Ramp0.Par.x₁, P]")
    src = src.replace("[rho, P]", "[rho, Ramp0.Par.x₁, P]")
    src = src.replace("S.P.f_sq, ← S.x_eq", """show (5/3*S.P.l*S.P.f 0 (k/800))^2 =
    (5/3*S.P.l)^2/(1+S.P.X (k/800)^2)^2 by
      simp only [Ramp0.Par.f, Matrix.cons_val_zero]; rw [mul_one_div, div_pow],
    ← S.x_eq""")
    src = prior.replace(src, "  (decide (S.factor", """  (decide (11/25*((5/3*S.l)/(1+S.x k ^ 2))^2*(4*(k:ℚ)+13) ≤ S.pay U k*800^2) &&
  (decide (S.factor""")
    src = prior.replace(src, "(B k:ℚ)/2^40)))))", "(B k:ℚ)/2^40))))))")
    src = src.replace(":= h.2.2.2.", ":= h.2.2.2.2.")
    src = prior.replace(src, "theorem cell_le_value", """include rows in
theorem reserve {k : ℕ} (hk : k < 801) :
    11/25*(5/3*S.P.l*S.P.f 0 (k/800))^2*(4*((k:ℝ)/800*((800:ℕ):ℝ))+13) ≤
      (√S.P.mu * Profile.g (ur U) S.L 0 (k/800))^2*((800:ℕ):ℝ)^2 := by
  have h := rows k hk
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← pay_eq (profile rows) hk, show (k:ℝ)/800*((800:ℕ):ℝ) = k by push_cast; ring]
  simp only [Ramp0.Par.f, Matrix.cons_val_zero, mul_one_div, ← S.x_eq]
  have r := (Rat.cast_le (K := ℝ)).mpr h.2.2.2.1
  push_cast at r ⊢
  exact r

theorem cell_le_value""")
    return src


def pairs(src):
    src = scales(src).replace("import CountCore", "import DepthCore")
    src = src.replace(".base_count ", ".normalized_base ")
    src = src.replace("(m₁ := 2*S.P.l)", "(m₁ := 5/3*S.P.l)")
    src = prior.replace(src, "S.P.f2 pr.g2 (fun y z _ _ => S.P.e1 y z) (fun x _ _ => by", """S.P.sharp_f2 pr.g2 (fun y z _ _ => by
        exact (S.P.e1 y z).trans_eq (by ring)) (fun x => by""")
    src = prior.replace(src, "exact Spec.covers hr hi)", """exact Spec.covers hr hi) (fun x => by
        obtain ⟨i,hi,eq⟩ := count_existsD (s := s) hb x
        rw [eq]
        exact Spec.reserve hr hi)""")
    return src.replace("Spec", "DepthSpec")
