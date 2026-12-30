import InsetLineTools

/-!
# Reading the charge with one extra block of states

The uncoupled part uses the original transition matrices. Only the
forcing term below depends on which end of a word is being read.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section

variable {I : Type} [Fintype I] {a : Basis I}

def ext (a : Basis I) (d : Bool) := fun i => a.col true i ⋆ᵣ letter [d]

def masked (a : Basis I) (w : Word) := a.trans false *ᵥ vec (ext a false) w

def turned (a : Basis I) (w : Word) :=
  a.trans true *ᵥ vec (ext a false) w + a.trans false *ᵥ vec (ext a true) w

theorem ext_empty (a : Basis I) (d : Bool) : vec (ext a d) [] = 0 := by
  funext i
  simp [vec,ext,mul_nil,letter_apply]

theorem ext_at (a : Basis I) (d c : Bool) (w : Word) :
    vec (ext a d) (w ++ [c]) = if c = d then vec (a.col true) w else 0 := by
  funext i
  simp only [vec,ext,indicator]
  split <;> rfl

theorem mask_at (a : Basis I) (w : Word) :
    vec (fun i => mark (a.col true i)) w = vec (a.col true) w - masked a w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [masked,ext_empty,mulVec_zero,sub_zero]
    funext i
    simp [vec,mark,highEnd,empty]
  | append_singleton w d _ =>
    have ht (k : Bool) : empty (w ++ [k]) = 0 := by cases w <;> rfl
    rw [masked,ext_at,track]
    cases d
    · rw [ite_eq_left rfl,sub_self]
      funext i
      simp [vec,mark,highEnd,endOne,ht]
    · rw [ite_eq_right (by decide),mulVec_zero,sub_zero,← track]
      funext i
      simp [vec,mark,highEnd,endOne,ht]

theorem turn_at (a : Basis I) (w : Word) :
    vec (fun i => flipMap (a.col true i)) w = turned a w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [turned,ext_empty,ext_empty,mulVec_zero,mulVec_zero,add_zero]
    funext i
    simp [vec,show ⇑flipMap = flip from rfl,flip,reflected]
  | append_singleton w d _ =>
    have he : vec (fun i => flipMap (a.col true i)) (w ++ [d]) =
        vec (a.col true) (w ++ [!d]) := by
      funext i
      simp [vec,show ⇑flipMap = flip from rfl,flip,reflected,toggle]
    rw [he,track,turned,ext_at,ext_at]
    cases d <;> simp

def forcing (a : Basis I) (left : Bool) (e : ℝ) (d : Bool)
    (x m f : I → ℝ) : I → ℝ := fun i =>
  if left then -a.tag i * sign [d] *
    (e * (a.trans (!d) *ᵥ x) i + 2 * (a.trans (!d) *ᵥ (x-m)) i)
  else -a.tag i * (e * (a.trans (!d) *ᵥ x) i +
    2 * sign [d] * (if d then (a.trans d *ᵥ f) i else 0))

def shocks (a : Basis I) (left : Bool) (e : ℝ) :=
  fun i => pulse left e (a.col true i)

theorem shock_start (a : Basis I) (left : Bool) (e : ℝ) : vec (shocks a left e) [] = 0 := by
  funext i
  cases left <;> simp [vec,shocks,pulse,plus,reflected,grade]

theorem after_charge (h : a.Valid) (e : ℝ) (d : Bool) (i : I) (w : Word) :
    pulse false e (a.col true i) (w ++ [d]) =
      pulse false e (snoc d (a.col true i)) w -
      a.tag i * (e * snoc (!d) (a.col true i) w +
        2 * sign [d] * (if d then flipMap (snoc d (a.col true i)) w else 0)) := by
  simp only [pulse,LinearMap.coe_mk,AddHom.coe_mk,Bool.false_eq_true,↓reduceIte,
    show ⇑flipMap = flip from rfl,flip,snoc_rev,a.mirror_col,twice]
  change grade (charge e (a.col false i)) ((w ++ [d]).reverse) = _
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append]
  exact last_charge e (h.pure false i) d w.reverse

theorem shock_next (h : a.Valid) (left : Bool) (e : ℝ) (d : Bool) (w : Word) :
    vec (shocks a left e) (w ++ [d]) =
      a.trans d *ᵥ vec (shocks a left e) w +
      forcing a left e d (vec (a.col true) w) (masked a w) (turned a w) := by
  funext i
  change pulse left e (a.col true i) (w ++ [d]) = _
  rw [Pi.add_apply]
  cases left
  · rw [after_charge h,snoc_col,snoc_col,build_linear,build_linear,build_at,build_at,
      build_at,turn_at]
    simp only [forcing,Bool.false_eq_true,↓reduceIte,_root_.neg_mul,sub_eq_add_neg]
    rfl
  · have hv := first_charge e (h.pure true i) d w
    change pulse true e (a.col true i) (w ++ [d]) =
      pulse true e (snoc d (a.col true i)) w -
        a.tag i * sign [d] * (e * snoc (!d) (a.col true i) w +
          2 * mark (snoc (!d) (a.col true i)) w) at hv
    rw [hv,snoc_col,snoc_col,build_linear,build_linear,build_at,build_at,build_at,mask_at]
    simp only [forcing,↓reduceIte,_root_.neg_mul,sub_eq_add_neg]
    rfl

end
end Theory.KitaevCut.Inset.Ends.Line
