import InsetStrictGainPair
import InsetStrictGainEnergy
import InsetStrictStoreCompare

/-!
# Exact coordinates for the block diagonal model
-/
set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Guard Matrix Finset
noncomputable section

structure Exact (d : ℕ) where
  a : C d
  b : C d
  p : C d
  q : C d
  T : Bool → H d

namespace Exact
variable {d : ℕ} (x : Exact d)
def mass := x.a ⬝ᵥ x.b
def u := x.T true *ᵥ x.b
end Exact

theorem append_pair {n m : ℕ} (x y : C n) (z w : C m) :
    Fin.append x z ⬝ᵥ Fin.append y w = x ⬝ᵥ y + z ⬝ᵥ w := by
  rw [dotProduct,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,dotProduct]

def joinMat {n m : ℕ} (X : H n) (Y : H m) : H (n+m) :=
  Matrix.of (Fin.append (fun i => Fin.append (X i) (0 : C m))
    (fun j => Fin.append (0 : C n) (Y j)))

theorem col_join {n m : ℕ} (X : H n) (Y : H m) (u : C n) (v : C m) :
    joinMat X Y *ᵥ Fin.append u v = Fin.append (X *ᵥ u) (Y *ᵥ v) := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [mulVec,joinMat,of_apply,Fin.append_left,append_pair,zero_dotProduct,add_zero]
  · intro j
    simp only [mulVec,joinMat,of_apply,Fin.append_right,append_pair,zero_dotProduct,zero_add]

theorem row_join {n m : ℕ} (X : H n) (Y : H m) (u : C n) (v : C m) :
    Fin.append u v ᵥ* joinMat X Y = Fin.append (u ᵥ* X) (v ᵥ* Y) := by
  ext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;>
    rw [vecMul,dotProduct,Fin.sum_univ_add] <;>
    simp [joinMat,Fin.append_left,Fin.append_right,vecMul,dotProduct]

namespace Joint
variable (J : Joint) {L K : Proposal} (h : Accepted J.w.s J.n L) (g : Accepted J.v.s J.m K)

def ideal : Exact J.d where
  a := Fin.append (J.w.s.head J.n StrictStorage.eps) (- J.v.s.u J.m)
  b := Fin.append (J.w.s.v J.n) (J.v.s.v J.m)
  p := Fin.append (StrictRun.P h StrictStorage.eps) (- StrictRun.P g (J.v.weight J.m))
  q := Fin.append (StrictRun.Q h StrictStorage.eps) (StrictRun.Q g (J.v.weight J.m))
  T e := joinMat (J.w.s.trans J.n e) (J.v.s.trans J.m e)

theorem ideal_u : (J.ideal h g).u =
    Fin.append (J.w.s.trans J.n true *ᵥ J.w.s.v J.n)
      (J.v.s.trans J.m true *ᵥ J.v.s.v J.m) :=
  col_join _ _ _ _

theorem split_eq (s : Dyadic.Data) {n : ℕ} (e : Bool) (i j : Fin n) :
    s.trans n e i j = (split s e i j:ℝ) / 2^84 := by
  rw [Dyadic.Data.trans,of_apply,split]
  split <;> simp

theorem ideal_T (e : Bool) (i j : Fin J.d) :
    (J.ideal h g).T e i j = (J.T e i j:ℝ)/2^84 := by
  refine Fin.addCases (m := J.n) (n := J.m) ?_ ?_ i <;> intro a <;>
    refine Fin.addCases (m := J.n) (n := J.m) ?_ ?_ j <;> intro b <;>
    simp [ideal,joinMat,T,Fin.append_left,Fin.append_right,a.isLt,b.isLt,split_eq]

theorem odd_eq (s : Dyadic.Data) {n : ℕ} (i j : Fin n) :
    s.trans n true i j = (oddEntry s i j:ℝ) / 2^84 := by
  rw [split_eq,split,oddEntry]
  cases s.odd i <;> cases s.odd j <;> simp

theorem odd_product (v : StrictGain.Short) {m : ℕ} (i : Fin m) :
    (v.s.trans m true *ᵥ v.s.v m) i = StrictStorage.twice (v.oddOut m i) := by
  rw [StrictStorage.twice,Short.oddOut,Guard.total_eq,← Fin.sum_univ_eq_sum_range]
  push_cast
  rw [mulVec,dotProduct,Finset.mul_sum,Finset.sum_div]
  apply sum_congr rfl
  intro j _
  rw [odd_eq,Dyadic.Data.v]
  ring

end Joint
end
end Theory.KitaevCut.Inset.Machine.StrictGain
