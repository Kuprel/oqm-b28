import InsetDefectShift

/-!
# Linear realization of the five residual blocks

In the fourth block the y-delay precedes the x-delay. The radius
will be applied to each transition only after this identification.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Defect
noncomputable section

variable {E : Type}

def unpack (x : Vec E) : Slots E :=
  ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2⟩

@[simp] theorem unpack_vec (z : Slots E) : unpack z.vec = z := rfl

@[simp] theorem vec_unpack (x : Vec E) : (unpack x).vec = x := rfl

variable [AddCommGroup E] [Module ℝ E] (M : Model E) (e : ℝ)

def finish : Vec E →ₗ[ℝ] ℝ where
  toFun x := M.endValue e (unpack x)
  map_add' := by
    intro u v
    simp only [Model.endValue,unpack,Prod.fst_add,Prod.snd_add,map_add]
    ring
  map_smul' := by
    intro c u
    simp only [Model.endValue,unpack,Prod.smul_fst,Prod.smul_snd,map_smul,
      RingHom.id_apply,smul_eq_mul]
    ring

def advance (t : Bool) : Vec E →ₗ[ℝ] Vec E where
  toFun x := (M.next e t (unpack x)).vec
  map_add' := by
    intro u v
    cases t <;> simp only [Model.next, Slots.vec, unpack, Prod.fst_add,
      Prod.snd_add, map_add, smul_sub, smul_add, _root_.mul_add, add_smul,
      neg_add, Prod.mk_add_mk, zero_add, Prod.mk.injEq]
    all_goals repeat' first | constructor | abel
  map_smul' := by
    intro c u
    cases t <;> simp only [Model.next, Slots.vec, unpack, Prod.smul_fst,
      Prod.smul_snd, map_smul, RingHom.id_apply, Prod.smul_mk,
      smul_zero, Prod.mk.injEq]
    all_goals repeat' first | constructor | (simp only [smul_eq_mul]; module) | module

theorem finish_vec (z : Slots E) : finish M e z.vec = M.endValue e z := rfl

theorem advance_vec (t : Bool) (z : Slots E) :
    advance M e t z.vec = (M.next e t z).vec := rfl

end
end Theory.KitaevCut.Inset.Machine.Defect
