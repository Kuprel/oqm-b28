import InsetShellGram

/-!
# Sparse lists as coefficient matrices

The interpretation sums entries with repeated indices. No sorting
or uniqueness property of the input lists is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Theory.KitaevCut.Inset.Machine.Shell
open Ends Guard Matrix Finset KitaevCheck
abbrev I := Fin 26
abbrev J := Fin 38

theorem point_sum (u : Rect) (x : Entry) :
    (∑ i : I, ∑ j : J, (x.amount * (if x.i%26 = i.val ∧ x.j%38 = j.val then 1 else 0)) * u i j)
      = x.amount * u (x.i%26) (x.j%38) := by
  let c : I := ⟨x.i%26,Nat.mod_lt _ (by decide)⟩
  let d : J := ⟨x.j%38,Nat.mod_lt _ (by decide)⟩
  have a (i : I) : x.i%26 = i.val ↔ c = i := by change c.val = i.val ↔ _;exact Fin.val_inj
  have b (j : J) : x.j%38 = j.val ↔ d = j := by change d.val = j.val ↔ _;exact Fin.val_inj
  simp [a,b,ite_and,mul_ite,ite_mul,c,d]

theorem as_sum (u : Rect) (xs : List Entry) :
    eval u xs = ∑ i : I, ∑ j : J, atPair xs i j * u i j := by
  induction xs with
  | nil => simp [atPair,eval]
  | cons x xs ih =>
    unfold atPair at ih ⊢
    simp only [eval,ih,_root_.add_mul,Finset.sum_add_distrib,point_sum]

theorem as_real (u : Rect) (xs : List Entry) :
    (eval u xs:ℝ) = ∑ i : I, ∑ j : J, (atPair xs i j:ℝ) * u i j := by
  simp only [as_sum u xs,Int.cast_sum,Int.cast_mul]

end Theory.KitaevCut.Inset.Machine.Shell
