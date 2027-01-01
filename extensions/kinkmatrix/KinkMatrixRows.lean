import KinkMatrixInterpolate

/-!
# Stack, restrict and add integer rows
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkMatrix
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
variable {k l d : ℕ} {b c : ℤ}

open KinkWindow

def both (x y : V n) : V (n+1) := Sum.elim x y

def stack (X Y : ZM n k) : ZM (n+1) k := Sum.elim X Y
def fst (X : ZM (n+1) k) : ZM n k := X ∘ Sum.inl
def snd (X : ZM (n+1) k) : ZM n k := X ∘ Sum.inr
def ident (n : ℕ) : ZM n n := fun i j => if i = j then 1 else 0
def empty (n m : ℕ) : ZM n m := fun _ _ => 0

theorem lo_both (x y : V n) : lo (both x y) = x := rfl
theorem hi_both (x y : V n) : hi (both x y) = y := rfl

theorem recover (x : V (n+1)) : both (lo x) (hi x) = x :=
  by_parts rfl rfl

theorem both_scale (s : ℝ) (x y : V n) : both (s • x) (s • y) = s • both x y :=
  by_parts rfl rfl

theorem both_linear (s t : ℝ) (x y z w : V n) :
    s • both x y + t • both z w = both (s • x + t • z) (s • y + t • w) :=
  by_parts rfl rfl

theorem put_stack (X Y : ZM n k) (x : V k) : put (stack X Y) x = both (put X x) (put Y x) :=
  by_parts rfl rfl

theorem put_fst (X : ZM (n+1) k) (x : V k) : put (fst X) x = lo (put X x) := rfl
theorem put_snd (X : ZM (n+1) k) (x : V k) : put (snd X) x = hi (put X x) := rfl

theorem put_ident (x : V n) : put (ident n) x = x := by
  have h : mat (ident n) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    simp only [mat,ident,apply_ite Int.cast,Int.cast_one,Int.cast_zero]
  rw [put,h,one_mulVec]

theorem put_empty (n : ℕ) (x : V k) : put (empty n k) x = 0 := by
  have h : mat (empty n k) = 0 := by ext;simp only [mat,empty,Int.cast_zero,Matrix.zero_apply]
  rw [put,h,zero_mulVec]

theorem put_plus (A B : ZM n k) (x : V k) :
    put (plus A B) x = put A x + put B x := by
  have h : mat (plus A B) = mat A + mat B := by ext;simp [mat,plus]
  rw [put,h,add_mulVec]; rfl

theorem put_sub (A B : ZM n k) (x : V k) :
    put (sub A B) x = put A x - put B x := by
  have h : mat (sub A B) = mat A - mat B := by ext;simp [mat,sub]
  rw [put,h,sub_mulVec]; rfl

theorem put_scale (b : ℤ) (A : ZM n k) (x : V k) :
    put (scale b A) x = (b:ℝ) • put A x := by
  have h : mat (scale b A) = (b:ℝ) • mat A := by ext;simp [mat,scale]
  rw [put,h,smul_mulVec]; rfl

end
end Theory.KitaevCut.KinkMatrix
