import RenewalSubstitutionMatch

/-!
# Right substitutions by reflection

For an end read from right to left, the peeling column is stored in its
own orientation. The output and the middle use physical order.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
variable {a : Basis I} {b : Basis J} {c : Basis K}
variable {u v : Series} {n : ℕ}

omit [DecidableEq I] in
theorem Basis.reflect_left (a : Basis I) (i : I) :
    reflected (a.col true i) = a.col false i := by rw [a.mirror_col,twice]

omit [DecidableEq I] [DecidableEq J] in
theorem inserted_rev (hu : Stops n u) (z : Bool) (i : I) (j : J) (p q : Series) :
    reflected (inserted z p q (a.col true i) (b.col false j) u) =
    inserted z (reflected q) (reflected p) (b.col true j) (a.col false i) (reflected u) := by
  rw [← inserted_flip hu,← b.mirror_col,a.reflect_left]

theorem right_substitution (ha : a.Stable) (hb : b.Stable) (hc : c.Stable)
    (hu : Stops n u) (hv : Stops n v) {L : Joint K I} (hL : Resolves (mixedStep c a) L)
    (z : Bool) (i : I) (j : J) (h : K) (p q k : Series) :
    pair 1 (inserted z p q (a.col true i) (b.col false j) u)
      (peel true k v ⋆ᵣ c.col false h) =
    subForm L z b a c j i h (reflected q) (reflected p) k (reflected u) (reflected v) := by
  rw [← pair_reverse,inserted_rev hu,Tree.reflected_mul,← c.mirror_col,reverse_peel,twice]
  exact left_substitution hb ha hc hu.mirror hv.mirror hL z j i h _ _ k

end
end Theory.KitaevCut.Renewal.Ends
