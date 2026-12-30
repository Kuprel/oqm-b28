import InsetGuardStable

/-!
# The two infinite zero runs use a single invertible map
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Guard
open Defect Machine.Dyadic
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Model E}

def remove (M : Model E) : E →ₗ[ℝ] E := LinearMap.id - M.T false

omit [FiniteDimensional ℝ E] in
theorem remove_apply (x : E) : remove M x = x - M.T false x := rfl

omit [FiniteDimensional ℝ E] in
theorem no_fixed (h : M.Contraction 1.0125) (x : E) (hx : M.T false x = x) :
    x = 0 := by
  obtain ⟨θ,_,lt,hs⟩ := h
  have p := hs x
  simp only [push,Model.step,hx] at p
  by_contra hn
  have hp : 0 < ‖x‖^2 := by have := norm_pos_iff.mpr hn; positivity
  have hlt := mul_lt_mul_of_pos_right lt hp
  linarith only [p,hlt,hp,sq_nonneg ‖M.T true x‖]

def solve (h : M.Contraction 1.0125) : E ≃ₗ[ℝ] E := by
  have hi : Function.Injective (remove M) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    exact no_fixed h x (sub_eq_zero.mp hx).symm
  exact LinearEquiv.ofBijective (remove M) ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

theorem left_solve (h : M.Contraction 1.0125) :
    (solve h).symm M.a - M.T false ((solve h).symm M.a) = M.a :=
  (solve h).apply_symm_apply M.a

theorem right_solve (h : M.Contraction 1.0125) :
    let q := M.b.comp (solve h).symm.toLinearMap
    q - q.comp (M.T false) = M.b := by
  ext x
  change M.b ((solve h).symm x) - M.b ((solve h).symm (M.T false x)) = M.b x
  rw [← map_sub,← map_sub]
  exact congrArg M.b ((solve h).symm_apply_apply x)

variable {s : Data} {n : ℕ} {V : Proposal}
variable (h : Accepted s n V) (e : ℝ)

def initial := model s e h.basis 0 0

def resolver := solve (M := initial h e) (h.stable e 0 0).contract

def left := (resolver h e).symm (initial h e).a

def right := (initial h e).b.comp (resolver h e).symm.toLinearMap

def actual := model s e h.basis (left h e) (right h e)

theorem Accepted.ends : (actual h e).Ends :=
  ⟨left_solve (M := initial h e) (h.stable e 0 0).contract,
   right_solve (M := initial h e) (h.stable e 0 0).contract⟩

theorem Accepted.eq_series : (actual h e).W = s.W n e :=
  same_series _ _ _ _

def Accepted.runs : Ends.Automata.Runs (s.W n e) := by
  rw [← h.eq_series e]
  exact Ends.Automata.Runs.contract (by norm_num : (1:ℝ) < 1.0125)
    (h.stable e _ _).contract (h.ends e)

end
end Theory.KitaevCut.Inset.Machine.Guard
