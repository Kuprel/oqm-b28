import KinkNextWindow
import PackFormSegment
import KinkMatrixVisible

/-! Operators for the two endpoints and the interior. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkNext
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
open KinkWindow

open KinkMatrix PackForm
variable {a₀ a₁ : ℤ}

def param (p : ℤ) := (p:ℝ)/1000
def minusD (p : ℤ) := scale (-1) (charge p 5 (ident 5))
def shut (p : ℤ) := stack (scale 4000 (ident 5)) (minusD p)
def initial := stack (scale 4000 (ident 5)) (empty 5 5)
def openEnd : ZM 6 5 := empty 6 5

def fold6 : ZM 6 7 :=
  stack (scale 4000 (sumLast 5 (fst (ident 7)))) (scale 4000 (sumLast 5 (snd (ident 7))))

def drop6 (p : ℤ) : ZM 6 7 :=
  stack (scale 4000 (fst (fst (ident 7))))
    (plus (scale 4000 (fst (snd (ident 7)))) (scale (4*p) (snd (fst (ident 7)))))

structure Begin (p : ℤ) (A : Point 5 7 6) : Prop where
  src : A.src = openEnd
  dst : A.dst = initial
  sign : Signs A.test p 4 (ident 5) (empty 5 5)

structure Finish (p : ℤ) (A : Point 5 7 6) : Prop where
  src : A.src = shut p
  dst : A.dst = openEnd
  sign : Signs A.test p 4 (ident 5) (minusD p)

structure Inside (p : ℤ) (A : Point 7 8 6) : Prop where
  src : A.src = fold6
  dst : A.dst = drop6 p
  sign : Signs A.test p 4 (fst (ident 7)) (scale 4000 (snd (ident 7)))

theorem minus_apply (p : ℤ) (x : V 5) :
    put (minusD p) x = (4000:ℝ) • -(D (param p) 5 *ᵥ x) := by
  rw [minusD,put_scale,Int.cast_neg,Int.cast_one,neg_one_smul,charge_apply,put_ident,smul_neg]
  rfl

theorem shut_apply (p : ℤ) (x : V 5) :
    put (shut p) x = (4000:ℝ) • both x (-(D (param p) 5 *ᵥ x)) := by
  rw [shut,put_stack,minus_apply,put_scale,put_ident,Int.cast_ofNat,both_scale]

theorem initial_apply (x : V 5) :
    put initial x = (4000:ℝ) • both x 0 := by
  rw [initial,put_stack,put_scale,put_ident,Int.cast_ofNat,put_empty,← both_scale,smul_zero]

theorem fold_apply (x y : V 6) :
    put fold6 (both x y) = (8000:ℝ) • both (avg 5 x) (avg 5 y) := by
  rw [fold6,put_stack,put_scale,put_scale,sumLast_apply,sumLast_apply,put_fst,put_snd,
    put_ident,lo_both,hi_both,Int.cast_ofNat,both_scale,both_scale,smul_smul]
  norm_num

theorem drop_apply (p : ℤ) (x y : V 6) :
    put (drop6 p) (both x y) = (4000:ℝ) • both (lo x) (KinkWindow.pass (param p) x y) := by
  simp only [drop6,put_stack,put_plus,put_scale,put_fst,put_snd,put_ident,lo_both,hi_both,
    Int.cast_ofNat,Int.cast_mul,← both_scale,KinkWindow.pass,param]
  congr 1
  module

theorem fixed_at (he : s+t = 1) (v : V n) : s • v + t • v = v := by
  rw [← add_smul,he,one_smul]

theorem begin_at {A B : Point 5 7 6} (ha : Begin a₀ A) (hb : Begin a₁ B)
    (he : s+t = 1) (x : V 5) :
    atPoint s t A.src B.src x = 0 ∧ atPoint s t A.dst B.dst x = (4000:ℝ) • both x 0 := by
  rw [atPoint,atPoint,ha.src,hb.src,ha.dst,hb.dst,fixed_at he,fixed_at he,openEnd,put_empty,
    initial_apply]
  exact ⟨rfl,rfl⟩

theorem end_at {A B : Point 5 7 6} (ha : Finish a₀ A) (hb : Finish a₁ B)
    (he : s+t = 1) (x : V 5) :
    atPoint s t A.src B.src x = (4000:ℝ) •
      both x (-(D (s*param a₀+t*param a₁) 5 *ᵥ x)) ∧ atPoint s t A.dst B.dst x = 0 := by
  rw [atPoint,atPoint,ha.src,hb.src,ha.dst,hb.dst,fixed_at he,openEnd,put_empty,
    shut_apply,shut_apply,smul_comm s,smul_comm t,← smul_add,both_linear,fixed_at he,
    smul_neg,smul_neg,← neg_add,affine_action _ _ _ _ he]
  exact ⟨rfl,rfl⟩

theorem inside_at {A B : Point 7 8 6} (ha : Inside a₀ A) (hb : Inside a₁ B)
    (he : s+t = 1) (x y : V 6) :
    atPoint s t A.src B.src (both x y) = (8000:ℝ) • both (avg 5 x) (avg 5 y) ∧
    atPoint s t A.dst B.dst (both x y) =
      (4000:ℝ) • both (lo x) (KinkWindow.pass (s*param a₀+t*param a₁) x y) := by
  rw [atPoint,atPoint,ha.src,hb.src,ha.dst,hb.dst,fixed_at he,fold_apply,
    drop_apply,drop_apply,smul_comm s,smul_comm t,← smul_add,both_linear,fixed_at he]
  refine ⟨rfl,?_⟩
  congr 2
  rw [KinkWindow.pass,KinkWindow.pass,KinkWindow.pass,smul_add,smul_add,add_add_add_comm,fixed_at he]
  module

end
end Theory.KitaevCut.KinkNext
