import InsetDefectFrame

/-!
# A finite stability test

The norm need not be Euclidean in the checker coordinates. In these
coordinates its Gram matrix is the stability certificate. We only need
the existence of a contraction factor strictly below one.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Defect
open Matrix
noncomputable section

variable {I E : Type} [Fintype I] [DecidableEq I]

theorem unit_shift {D : Matrix I I ℝ}
    (h : ∀ i j, |D i j + (if i = j then 1 else 0)| ≤ (1:ℝ)/(2*Fintype.card I))
    (x : I → ℝ) :
    value D x x + (1/2) * ∑ i, (x i)^2 ≤ 0 := by
  let H : Matrix I I ℝ := Matrix.of fun i j => D i j + if i = j then 1 else 0
  have hs : (Fintype.card I:ℝ) * (1 / (2 * Fintype.card I)) ≤ 1/2 := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card I)).eq_or_lt with h | h
    · rw [← h]
      norm_num
    · field_simp
      norm_num
  have hh : value H x x ≤ (1/2) * ∑ i, (x i)^2 := uniform h hs x
  have he : value H x x = value D x x + ∑ i, (x i)^2 := by
    simp only [value,H,Matrix.of_apply,_root_.mul_add,_root_.add_mul,Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_ite,ite_mul,sq]
  linarith

omit [DecidableEq I] in
theorem ceiling (D : Matrix I I ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : I → ℝ, value D x x ≤ C * ∑ i, (x i)^2 := by
  let v := ∑ i, ∑ j, |D i j|
  have h : ∀ i j, |D i j| ≤ v := by
    intro i j
    apply le_trans (b := ∑ k, |D i k|)
    · exact Finset.single_le_sum (f := fun k => |D i k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    · exact Finset.single_le_sum (f := fun i => ∑ k, |D i k|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hv : 0 ≤ v := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact ⟨1 + (Fintype.card I : ℝ) * v, le_add_of_nonneg_right (by positivity),
    uniform h (le_add_of_nonneg_left zero_le_one)⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : Model E) (r : ℝ)

def drift : LinearMap.BilinForm ℝ E :=
  LinearMap.BilinForm.comp (innerₗ E) (r • M.T false) (r • M.T false) +
  LinearMap.BilinForm.comp (innerₗ E) (r • M.T true) (r • M.T true) - innerₗ E

theorem drift_value (x : E) :
    drift M r x x = push M.step r (fun y => ‖y‖^2) x - ‖x‖^2 := by
  have hn (y : E) : innerₗ E y y = ‖y‖^2 := real_inner_self_eq_norm_sq y
  simp only [drift,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.BilinForm.comp_apply,
    LinearMap.smul_apply,map_smul,smul_eq_mul,hn,push,Model.step]
  ring

def StableBasis (b : Module.Basis I ℝ E) : Prop :=
  ∀ i j, |drift M r (b i) (b j) + (if i = j then 1 else 0)| ≤ (1:ℝ)/(2*Fintype.card I)

variable {M r} {b : Module.Basis I ℝ E}

theorem StableBasis.contract (h : StableBasis M r b) : M.Contraction r := by
  obtain ⟨C,hc,hg⟩ := ceiling (entries b (innerₗ E))
  have cp : 0 < C := by linarith
  refine ⟨1-1/(2*C),sub_nonneg.mpr ?_,sub_lt_self _ (by positivity),?_⟩
  · exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  intro x
  have h₀ := unit_shift (D := entries b (drift M r)) h (b.equivFun x)
  have h₁ := hg (b.equivFun x)
  rw [entries_value,drift_value] at h₀
  rw [entries_value, show innerₗ E x x = ‖x‖^2 from real_inner_self_eq_norm_sq x] at h₁
  have h₂ : 1 / (2*C) * ‖x‖^2 ≤ (1/2) * ∑ i, (b.equivFun x i)^2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

end
end Theory.KitaevCut.Inset.Machine.Defect
