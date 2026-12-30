import InsetStrictStoreAxes

/-!
# Reading the exact initial vector, final vector and transitions
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
noncomputable section

structure Values (n : ℕ) where
  a : Fin n → ℝ
  b : Fin n → ℝ
  p : Fin n → ℝ
  q : Fin n → ℝ
  u : Fin n → ℝ
  v : Fin n → ℝ
  w : Fin n → ℝ
  T : Bool → Fin n → Fin n → ℝ

variable {n : ℕ} (z : Values n) (e : ℝ)

def firstValue : Site n → ℝ
  | .A i | .C i => z.a i
  | .B i => (e+2)*z.a i
  | .Y => e/2
  | .X => 0
  | .F i => -e*z.w i

def finalValue : Site n → ℝ
  | .C i => 2*z.u i + e*z.v i
  | .X => -2
  | .F i => z.b i
  | _ => 0

def edge : Bool → Site n → Site n → ℝ
  | false, .A i, .A j => z.T false i j
  | true, .A i, .A j => -z.T true i j
  | false, .A i, .B j => e*z.T false i j
  | true, .A i, .B j => -(e+2)*z.T true i j
  | b, .B i, .F j => z.T (!b) i j
  | b, .C i, .C j | b, .F i, .F j => z.T b i j
  | true, .C i, .Y => z.u i
  | true, .C i, .X => z.b i
  | true, .C i, .F j => e*(z.b i*z.p j-z.q i*z.a j)
  | true, .Y, .F j | false, .X, .F j => -2*z.a j
  | _, _, _ => 0

variable {E : Type} [AddCommGroup E] [Module ℝ E] (B : Module.Basis (Fin n) ℝ E) (M : Model E)

def values : Values n where
  a := B.equivFun M.a
  b i := M.b (B i)
  p := B.equivFun M.p
  q i := M.q (B i)
  u i := M.b (M.T true (B i))
  v i := M.q (M.T true (B i))
  w := B.equivFun (M.T true M.p)
  T b i := B.equivFun (M.T b (B i))

theorem start_eq (h : M.b M.a = e/2) (i : Site n) :
    (axes B).equivFun (M.initial e).vec (number i) = firstValue (values B M) e i := by
  rw [read_axes]
  cases i <;> simp only [read,Model.initial,Slots.vec,map_smul,Pi.smul_apply,smul_eq_mul,
    firstValue,values,h]

theorem final_eq (i : Site n) :
    Defect.finish M e (axes B (number i)) = finalValue (values B M) e i := by
  rw [axes_at]
  change M.endValue e (Defect.unpack (state B i)) = _
  cases i <;> simp [state,Model.endValue,Defect.unpack,finalValue,values]

theorem advance_eq (b : Bool) (i j : Site n) :
    Defect.row (axes B) ((1.0125:ℝ) • Defect.advance M e b) (number i) (number j) =
      1.0125 * edge (values B M) e b i j := by
  rw [Defect.row,Matrix.of_apply,← Module.Basis.equivFun_apply,axes_at,
      LinearMap.smul_apply,map_smul,Pi.smul_apply,smul_eq_mul,read_axes]
  congr 1
  change read B (M.next e b (Defect.unpack (state B i))).vec j = _
  cases b <;> cases i <;> cases j <;>
    simp only [read,values,edge,Model.next,Slots.vec,Defect.unpack,state,map_zero,map_neg,
      map_add,map_sub,map_smul,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,
      Pi.zero_apply,smul_eq_mul,Bool.not_false,Bool.not_true] <;>
    simp

end
end Theory.KitaevCut.Inset.Machine.StrictStorage
