import InsetLowBasis
import InsetStrictGainControls

/-!
# Rational coefficients for exact short realizations

Keeping a positive denominator with each integer avoids a common
denominator across the zero-run solutions and the sparse transitions.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron

structure Coef where
  num : ℤ
  den : ℕ
  pos : 0 < den

namespace Coef

def int (z : ℤ) : Coef := ⟨z,1,by decide⟩
def times (x y : Coef) : Coef :=
  ⟨x.num*y.num,x.den*y.den,Nat.mul_pos x.pos y.pos⟩
def plus (x y : Coef) : Coef :=
  ⟨x.num*y.den+y.num*x.den,x.den*y.den,Nat.mul_pos x.pos y.pos⟩
def bit (x : ℤ) : Coef := ⟨x,2^84,by decide⟩
def dbl (x : ℤ) : Coef := ⟨x,2^168,by decide⟩
def near (x : Coef) := accurate x.num x.den
def grade (x : Coef) (a b : Bool) := (a == b || x.num == 0)
def equal (x y : Coef) := decide (x.num*y.den = y.num*x.den)

noncomputable section
def val (x : Coef) := (x.num:ℝ)/x.den
theorem pos_real (x : Coef) : 0 < (x.den:ℝ) := by exact_mod_cast x.pos
@[simp] theorem val_int (z : ℤ) : (int z).val = z := by simp [int,val]
@[simp] theorem val_bit (z : ℤ) : (bit z).val = (z:ℝ)/2^84 := by norm_num [bit,val]
@[simp] theorem val_dbl (z : ℤ) : (dbl z).val = (z:ℝ)/2^168 := by norm_num [dbl,val]
@[simp] theorem val_times (x y : Coef) : (times x y).val = x.val*y.val := by
  simp only [val,times,Nat.cast_mul,Int.cast_mul,div_mul_div_comm]
@[simp] theorem val_plus (x y : Coef) : (plus x y).val = x.val+y.val := by
  rw [val,val,val,div_add_div _ _ x.pos_real.ne' y.pos_real.ne']
  simp only [plus,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  ring

theorem sound {x y : Coef} (h : equal x y) : x.val = y.val := by
  rw [val,val,div_eq_div_iff x.pos_real.ne' y.pos_real.ne']
  exact_mod_cast (show x.num*y.den = y.num*x.den from of_decide_eq_true h)

def polarity (a : Bool) : ℝ := if a then -1 else 1
@[simp] theorem polarity_flip (a b : Bool) :
    polarity (a ^^ b) = polarity a * polarity b := by cases a <;> cases b <;> norm_num [polarity]
@[simp] theorem polarity_sq (a : Bool) :
    polarity a * polarity a = 1 := by cases a <;> norm_num [polarity]
theorem tagged {x : Coef} {a b : Bool} (h : x.grade a b) :
    polarity a * x.val = polarity b * x.val := by
  simp only [grade,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl|h
  · rfl
  · simp [val,h]

open Matrix Board
variable {I K : Type} [Fintype I] [Fintype K] {p : Frame I} {q : Frame K}
def mat (p : Frame I) (q : Frame K) (M : ℕ → ℕ → Coef) :=
  Matrix.of (fun i j => (M (p.val i) (q.val j)).val)
theorem matches_grid {M : ℕ → ℕ → Coef} {A : Board} (ha : Fits p.n q.n A)
    (h : ∀ i < p.n, ∀ j < q.n, (M i j).near (A.cell i j)) :
    Near p q A scale (mat p q M) (1/2^223) := by
  refine ⟨ha,scale_pos,fun i j => ?_⟩
  exact accurate.real (M _ _).pos (h _ (p.bound i) _ (q.bound j))
end
end Coef
end Theory.KitaevCut.Inset.Machine.Iron
