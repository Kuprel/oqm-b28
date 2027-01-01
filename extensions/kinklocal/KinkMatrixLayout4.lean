import KinkMatrixVisible

/-!
# The three sets of operators in the window test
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
variable {a₀ a₁ : ℤ} {X Y : ZM 4 4}

def param (p : ℤ) := (p:ℝ)/1000
def minusD (p : ℤ) := scale (-1) (charge p 3 (ident 3))
def shut (p : ℤ) := stack (scale 4000 (ident 3)) (minusD p)
def initial := stack (scale 4000 (ident 3)) (empty 3 3)
def openEnd : ZM 4 3 := empty 4 3

def fold4 : ZM 4 5 :=
  stack (scale 4000 (sumLast 3 (fst (ident 5)))) (scale 4000 (sumLast 3 (snd (ident 5))))

def drop4 (p : ℤ) : ZM 4 5 :=
  stack (scale 4000 (fst (fst (ident 5))))
    (plus (scale 4000 (fst (snd (ident 5)))) (scale (4*p) (snd (fst (ident 5)))))

structure Begin (p : ℤ) (A : Node 3 5) : Prop where
  src : A.src = openEnd
  dst : A.dst = initial
  sign : Signs A.test p 2 (ident 3) (empty 3 3)

structure Finish (p : ℤ) (A : Node 3 5) : Prop where
  src : A.src = shut p
  dst : A.dst = openEnd
  sign : Signs A.test p 2 (ident 3) (minusD p)

structure Inside (p : ℤ) (A : Node 5 6) : Prop where
  src : A.src = fold4
  dst : A.dst = drop4 p
  sign : Signs A.test p 4 (fst (ident 5)) (scale 4000 (snd (ident 5)))

theorem minus_apply (p : ℤ) (x : V 3) :
    put (minusD p) x = (4000:ℝ) • -(D (param p) 3 *ᵥ x) := by
  rw [minusD,put_scale,Int.cast_neg,Int.cast_one,neg_one_smul,charge_apply,put_ident,smul_neg]
  rfl

theorem shut_apply (p : ℤ) (x : V 3) :
    put (shut p) x = (4000:ℝ) • both x (-(D (param p) 3 *ᵥ x)) := by
  rw [shut,put_stack,minus_apply,put_scale,put_ident,Int.cast_ofNat,both_scale]

theorem initial_apply (x : V 3) :
    put initial x = (4000:ℝ) • both x 0 := by
  rw [initial,put_stack,put_scale,put_ident,Int.cast_ofNat,put_empty,← both_scale,smul_zero]

theorem fold_apply (x y : V 4) :
    put fold4 (both x y) = (8000:ℝ) • both (avg 3 x) (avg 3 y) := by
  rw [fold4,put_stack,put_scale,put_scale,sumLast_apply,sumLast_apply,put_fst,put_snd,
    put_ident,lo_both,hi_both,Int.cast_ofNat,both_scale,both_scale,smul_smul]
  norm_num

theorem drop_apply (p : ℤ) (x y : V 4) :
    put (drop4 p) (both x y) = (4000:ℝ) • both (lo x) (KinkWindow.pass (param p) x y) := by
  simp only [drop4,put_stack,put_plus,put_scale,put_fst,put_snd,put_ident,lo_both,hi_both,
    Int.cast_ofNat,Int.cast_mul,← both_scale,KinkWindow.pass,param]
  congr 1
  module

theorem fixed_at (he : s+t = 1) (v : V n) : s • v + t • v = v := by
  rw [← add_smul,he,one_smul]

theorem begin_at {A B : Node 3 5} (ha : Begin a₀ A) (hb : Begin a₁ B)
    (he : s+t = 1) (x : V 3) :
    atPoint s t A.src B.src x = 0 ∧ atPoint s t A.dst B.dst x = (4000:ℝ) • both x 0 := by
  rw [atPoint,atPoint,ha.src,hb.src,ha.dst,hb.dst,fixed_at he,fixed_at he,openEnd,put_empty,
    initial_apply]
  exact ⟨rfl,rfl⟩

theorem end_at {A B : Node 3 5} (ha : Finish a₀ A) (hb : Finish a₁ B)
    (he : s+t = 1) (x : V 3) :
    atPoint s t A.src B.src x = (4000:ℝ) •
      both x (-(D (s*param a₀+t*param a₁) 3 *ᵥ x)) ∧ atPoint s t A.dst B.dst x = 0 := by
  rw [atPoint,atPoint,ha.src,hb.src,ha.dst,hb.dst,fixed_at he,openEnd,put_empty,
    shut_apply,shut_apply,smul_comm s,smul_comm t,← smul_add,both_linear,fixed_at he,
    smul_neg,smul_neg,← neg_add,affine_action _ _ _ _ he]
  exact ⟨rfl,rfl⟩

theorem inside_at {A B : Node 5 6} (ha : Inside a₀ A) (hb : Inside a₁ B)
    (he : s+t = 1) (x y : V 4) :
    atPoint s t A.src B.src (both x y) = (8000:ℝ) • both (avg 3 x) (avg 3 y) ∧
    atPoint s t A.dst B.dst (both x y) =
      (4000:ℝ) • both (lo x) (KinkWindow.pass (s*param a₀+t*param a₁) x y) := by
  rw [atPoint,atPoint,ha.src,hb.src,ha.dst,hb.dst,fixed_at he,fold_apply,
    drop_apply,drop_apply,smul_comm s,smul_comm t,← smul_add,both_linear,fixed_at he]
  refine ⟨rfl,?_⟩
  congr 2
  rw [KinkWindow.pass,KinkWindow.pass,KinkWindow.pass,smul_add,smul_add,add_add_add_comm,fixed_at he]
  module

end
end Theory.KitaevCut.KinkMatrix
