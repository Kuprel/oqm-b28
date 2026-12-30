import RenewalEndSubstitution

/-!
# Realizations of finite lists of substitutions

All output columns at an end share a representation. Stability of
that representation and the opposite end suffices for the mixed solve.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J K A : Type} [Fintype I] [Fintype J] [Fintype K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
variable {a : Basis I} {b : Basis J} {d : Bool} {l : A → Substitution}

structure Realization (right : Bool) (l : A → Substitution) (b : Basis J) (K : Type)
    [Fintype K] [DecidableEq K] where
  aux : Basis K
  position : A → K
  outputs (i : A) : (l i).output = aux.col (!right) (position i)
  stable : aux.Stable
  inputs (i : A) : Fast (l i).input
  solve : Joint K J
  spec : Resolves (mixedStep aux b) solve

namespace Realization

theorem good (h : Realization d l b K) (i : A) : (l i).Good := by
  refine ⟨h.inputs i,?_⟩
  rw [h.outputs]
  exact h.stable.margin _ _

def atLeft (h : Realization false l b K) (a : Basis I) (u v : Series)
    (k : PairIndex I J) (i : A) :=
  (l i).coeff * subForm h.solve k.1 a b h.aux k.2.1.1 k.2.1.2 (h.position i)
    (a.col true k.2.2.1) (b.col false k.2.2.2) (l i).input u v

def atRight (h : Realization true l a K) (b : Basis J) (u v : Series)
    (k : PairIndex I J) (i : A) :=
  (l i).coeff * subForm h.solve k.1 b a h.aux k.2.1.2 k.2.1.1 (h.position i)
    (reflected (b.col false k.2.2.2)) (reflected (a.col true k.2.2.1))
    (l i).input (reflected u) (reflected v)

variable {u v : Series} {n : ℕ}

theorem left_pair (h : Realization false l b K) (ha : a.Stable) (hb : b.Stable)
    (hu : Stops n u) (hv : Stops n v) (k : PairIndex I J) (i : A) :
    pair 1 (tile a b k u) ((l i).applyTo false v) = h.atLeft a u v k i := by
  rw [Substitution.applyTo,pair_scale,h.outputs]
  exact congrArg (_ * ·) (left_substitution ha hb h.stable hu hv h.spec k.1
    k.2.1.1 k.2.1.2 (h.position i) _ _ _)

theorem right_pair (h : Realization true l a K) (ha : a.Stable) (hb : b.Stable)
    (hu : Stops n u) (hv : Stops n v) (k : PairIndex I J) (i : A) :
    pair 1 (tile a b k u) ((l i).applyTo true v) = h.atRight b u v k i := by
  rw [Substitution.applyTo,pair_scale,h.outputs]
  exact congrArg (_ * ·) (right_substitution ha hb h.stable hu hv h.spec k.1
    k.2.1.1 k.2.1.2 (h.position i) _ _ _)

end Realization

end
end Theory.KitaevCut.Renewal.Ends
