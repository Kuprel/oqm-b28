import RenewalResidual

/-!
# Nonnegativity of a supersolution

The large residual form need not be factored a second time. Its
one-step inequality suffices if the transition contracts some
nonnegative majorant of its negative part.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Machine
open Filter Topology
noncomputable section

variable {E : Type} {T : Bool → E → E} {r θ q : ℝ} {b X Y : E → ℝ}

theorem storage_of_envelope (hθ : 0 ≤ θ) (hq : θ < 1)
    (h : ∀ z, b z ^ 2 + push T r X z ≤ X z)
    (hy : ∀ z, push T r Y z ≤ θ*Y z)
    (hb : ∀ z, -X z ≤ Y z) : Storage T r b X := by
  have hh (n : ℕ) (z : E) : -X z ≤ θ^n*Y z := by
    induction n generalizing z with
    | zero => simpa using hb z
    | succ n ih =>
      have h1 := mul_le_mul_of_nonneg_left (add_le_add (ih (T false z)) (ih (T true z)))
        (sq_nonneg r)
      have h2 := mul_le_mul_of_nonneg_left (hy z) (pow_nonneg hθ n)
      have h3 := h z
      unfold push at h2 h3
      rw [pow_succ]
      linarith [sq_nonneg (b z)]
  refine ⟨fun z => ?_,h⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ hq).mul_const (Y z)
  rw [show (0:ℝ) * Y z = 0 by simp] at ht
  exact neg_nonpos.mp <| ge_of_tendsto ht (Eventually.of_forall fun n => hh n z)

/-- For rows use the norm from a positive definite stability certificate. -/
def Contracts {V : Type} [Norm V] (T : Bool → V → V) (r θ : ℝ) :=
  ∀ z, push T r (fun x => ‖x‖^2) z ≤ θ*‖z‖^2

theorem controlled {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (l : Column V) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ z, (l z)^2 ≤ d * ‖z‖^2 := by
  let f := LinearMap.toContinuousLinearMap l
  refine ⟨‖f‖^2, sq_nonneg _, fun z => ?_⟩
  have h := pow_le_pow_left₀ (norm_nonneg _) (f.le_opNorm z) 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow] at h
  exact h

theorem certify {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {T : Bool → V → V} (hq : θ < 1)
    (h : Contracts T r θ) (l : Column V) : Certified r T l := by
  obtain ⟨d,hd,hb⟩ := controlled l
  let k := d/(1-θ)
  have hk : 0 ≤ k := div_nonneg hd (sub_pos.mpr hq).le
  refine ⟨fun z => k*‖z‖^2,fun z => mul_nonneg hk (sq_nonneg _),fun z => ?_⟩
  have hd' : k*(1-θ) = d := div_mul_cancel₀ _ (sub_pos.mpr hq).ne'
  have hg := mul_le_mul_of_nonneg_left (h z) hk
  unfold push at hg ⊢
  linarith [hb z,congrArg (fun s => s*‖z‖^2) hd']

theorem Model.stable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {M : Model V} (hq : θ < 1)
    (h : Contracts M.step r θ) : M.Stable r :=
  ⟨certify hq h _,certify hq h _⟩

end
end Theory.KitaevCut.Renewal.Machine
