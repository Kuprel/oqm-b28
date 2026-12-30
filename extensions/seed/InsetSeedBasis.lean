import InsetSeedSeries

/-!
# Changing coordinates to use the stability metric

Only the transition and the two outside vectors determine the series.
The two zero-run vectors can be supplied in the new coordinates.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Dyadic
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (M : Model F) (v : E ≃ₗ[ℝ] F) (p : E) (q : Column E) (J : F →ₗ[ℝ] F)

def express (A : F →ₗ[ℝ] F) : E →ₗ[ℝ] E :=
  v.symm.toLinearMap.comp (A.comp v.toLinearMap)

@[simp] theorem express_apply (A : F →ₗ[ℝ] F) (x : E) :
    v (express v A x) = A (v x) := v.apply_symm_apply _

def rebase : Model E where
  T t := express v (M.T t)
  a := v.symm M.a
  b := M.b.comp v.toLinearMap
  p := p
  q := q

theorem link : (rebase M v p q).Maps M v.toLinearMap := by
  refine ⟨fun _ => rfl,fun i x => ?_⟩
  exact (express_apply v (M.T i) x).symm

theorem same_series : (rebase M v p q).W = M.W := by
  have h := (link M v p q).read (rebase M v p q).a
  rw [Model.W,← h]
  change M.read (v (v.symm M.a)) M.b = M.W
  rw [v.apply_symm_apply]
  rfl

theorem same_initial : (rebase M v p q).b (rebase M v p q).a = M.b M.a := by
  change M.b (v (v.symm M.a)) = M.b M.a
  rw [v.apply_symm_apply]

theorem same_signs (h : M.Symmetry J) :
    (rebase M v p q).Symmetry (express v J) := by
  constructor
  · apply v.injective
    simp only [rebase,express_apply,LinearEquiv.apply_symm_apply,h.start]
  · intro x
    change M.b (v (express v J x)) = M.b (v x)
    rw [express_apply,h.stop]
  · intro x
    apply v.injective
    simp only [rebase,express_apply,h.zero]
  · intro x
    apply v.injective
    simp only [rebase,map_neg,express_apply,h.one]

end
end Theory.KitaevCut.Inset.Machine.Dyadic
