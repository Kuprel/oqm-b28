import InsetLineCharge
import InsetChargeAndEnds
import InsetEndProjection

/-!
# Word sections and finite families

The same orientation is used for the two lists. In this orientation a
letter is appended at the inner end of the word.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def vec (f : I → Series) (w : Word) := fun i => f i w

def push (M : Matrix I J ℝ) (f : J → Series) := fun i => build f (M i)

theorem build_at (f : I → Series) (x : I → ℝ) (w : Word) :
    build f x w = x ⬝ᵥ vec f w := by
  simp only [build,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,dotProduct,vec]

omit [Fintype I] in
theorem push_at (M : Matrix I J ℝ) (f : J → Series) (w : Word) :
    vec (push M f) w = M *ᵥ vec f w := by
  funext i
  exact build_at _ _ _

omit [Fintype I] in
theorem push_push (M : Matrix I J ℝ) (N : Matrix J K ℝ) (f : K → Series) :
    push M (push N f) = push (M * N) f := by
  funext i w
  exact congrFun ((push_at M (push N f) w).trans (by rw [push_at, mulVec_mulVec,← push_at])) i

theorem build_linear (L : Series →ₗ[ℝ] Series) (f : I → Series) (x : I → ℝ) :
    L (build f x) = build (fun i => L (f i)) x := by
  simp only [build,map_sum,map_smul]

theorem build_nil (a : Basis I) (x : I → ℝ) : build (a.col true) x [] = x ⬝ᵥ a.seed := by
  rw [build_at]
  rfl

def reverse : Series →ₗ[ℝ] Series where
  toFun := reflected
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def endStep (d : Bool) : Series →ₗ[ℝ] Series where
  toFun := snoc d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mark : Series →ₗ[ℝ] Series where
  toFun := highEnd
  map_add' f g := by
    funext w
    simp only [highEnd,Pi.add_apply,endOne,Pi.smul_apply,smul_eq_mul]
    split <;> ring
  map_smul' := high_smul

def flip (v : Series) : Series := reflected (toggle (reflected v))

def flipMap : Series →ₗ[ℝ] Series where
  toFun := flip
  map_add' f g := congrArg reflected (toggle_add (reflected f) (reflected g))
  map_smul' c f := congrArg reflected (toggle_smul c (reflected f))

def pulse (left : Bool) (e : ℝ) : Series →ₗ[ℝ] Series where
  toFun := fun f => if left then plus e f else reflected (grade (charge e (reflected f)))
  map_add' f g := by
    cases left
    · exact congrArg reflected (by
        change grade (charge e (reflected f + reflected g)) = _
        rw [charge_add,grade_add] : grade (charge e (reflected (f+g))) =
          grade (charge e (reflected f)) + grade (charge e (reflected g)))
    · change plus e (f+g) = plus e f + plus e g
      rw [plus,plus,plus,charge_add,toggle_add,smul_add]
      abel
  map_smul' c f := by
    cases left
    · exact congrArg reflected (by
        change grade (charge e (c • reflected f)) = _
        rw [charge_smul,grade_smul] : grade (charge e (reflected (c • f))) =
          c • grade (charge e (reflected f)))
    · change plus e (c • f) = c • plus e f
      rw [plus,plus,charge_smul,toggle_smul,smul_add,smul_comm c (2 : ℝ)]

theorem snoc_rev (d : Bool) (f : Series) :
    snoc d f = reflected (tailAt d (reflected f)) := by
  funext w
  simp only [snoc,reflected,tailAt,List.reverse_cons,List.reverse_reverse]

theorem snoc_mul (d : Bool) (f g : Series) :
    snoc d (f ⋆ᵣ g) = f ⋆ᵣ snoc d g + g [] • snoc d f := by
  rw [snoc_rev,Tree.reflected_mul,tailAt_mul,add_comm]
  have hh (u v : Series) : reflected (u+v) = reflected u + reflected v := rfl
  have hs (r : ℝ) (u : Series) : reflected (r • u) = r • reflected u := rfl
  rw [hh,hs,Tree.reflected_mul,twice,← snoc_rev,← snoc_rev]
  rfl

theorem snoc_col (a : Basis I) (i : I) (d : Bool) :
    snoc d (a.col true i) = build (a.col true) (a.trans d i) := by
  funext w
  simp only [snoc,Basis.col,Basis.order,↓reduceIte,List.reverse_append,
    List.reverse_singleton,List.singleton_append,Basis.run,Matrix.mul_apply,
    build,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem track (a : Basis I) (w : Word) (d : Bool) :
    vec (a.col true) (w ++ [d]) = a.trans d *ᵥ vec (a.col true) w := by
  funext i
  change snoc d (a.col true i) w = _
  rw [snoc_col,build_at]
  rfl

theorem indicator (c d : Bool) (f : Series) (w : Word) :
    (f ⋆ᵣ letter [d]) (w ++ [c]) = if c = d then f w else 0 := by
  induction w generalizing f with
  | nil =>
    cases c <;> cases d <;> simp [mul,letter_apply,tailAt]
  | cons a w ih =>
    rw [List.cons_append,mul]
    have h : letter [d] (a :: (w ++ [c])) = 0 := by cases w <;> simp [letter_apply]
    rw [h,show f [] * (0:ℝ) = 0 by ring,zero_add]
    exact ih (tailAt a f)

end
end Theory.KitaevCut.Inset.Ends.Line
