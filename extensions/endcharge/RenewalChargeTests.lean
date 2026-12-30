import RenewalWindowRead

/-!
# Applying the two parity computations

The remaining identities compare scalar formulas in split coordinates.
The odd test can use different data and an arbitrary finite set of
output words. Its bounded perturbation is built from the supplied lists.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Model
open Matrix Galerkin Transfer
noncomputable section

variable {I J K L A B : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable [Fintype A] [Fintype B] {l : A → Substitution} {h : B → Substitution}
variable {m : Model I J} {r e : ℝ} {V W : Series} {c : Row}

def ReadsForm (m : Model I J) (e r s : ℝ)
    (x : Realization false l m.data.b K) (y : Realization true h m.data.a L)
    (d : Data I J) (S : Finset Word) : Prop :=
  ∀ {j : ℕ} {u : Series}, Short j u → Pure s u → u [] = 0 →
    d.total j r u =
      fullValue x y (tensors m.Y m.data.base) m.correction e s (coord r u) +
      nearSquares m.data.a m.data.b (tensors m.Y m.data.base) m.correction S (nearby (coord r u))

theorem Valid.even_read (hm : m.Valid c) (hr : 1 < r) (ht : m.FiniteTest c.d)
    (ho : opposite m.data.a.tag (tensors m.Y m.data.base)) (hd : Tree.Difference e r c.K W V)
    {x : Realization false l m.data.b K} {y : Realization true h m.data.a L}
    (hf : m.Displays e r c V l h) (he : m.ReadsForm e r 1 x y m.data ∅) :
    AtRadius e r W c (m.action r) (m.right r) := by
  apply hm.by_matrices hr ht hd
  intro j u hu hs
  have hp : Pure 1 u := by simp [Pure,hs.even]
  rw [hm.even_value (by linarith) ho x y hf (n := depth j) hu hs,he hu hp hs.empty]
  simp [nearSquares]

theorem Valid.odd_read (hm : m.Valid c) (hr : 1 < r)
    (ho : opposite m.data.a.tag (tensors m.Y m.data.base))
    {x : Realization false l m.data.b K} {y : Realization true h m.data.a L}
    {d : Data I J} (hd : d.Valid c.m c.g (-1)) {S : Finset Word}
    (he : m.ReadsForm e r (-1) x y d S) : OddTestAt e r c (m.action r) := by
  have hr0 : 0 < r := by linarith
  apply hd.odd (S := S) (boundary_decay hr0 x.good y.good)
  intro j u hu hs
  have hp : Pure (-1) u := by simp [Pure,hs]
  have hz : u [] = 0 := by
    by_contra hn
    linarith [hp.at_nil hn]
  have ht : Stops (depth j) u := hu
  rw [he hu hp hz,Model.action,full_pair x y hm.leftStable hm.rightStable hm.forms.left ht
    hz hp hr0.ne' (tensors_sym hm.first hm.second) ho,near_squares ht hz hr0.ne']

end
end Theory.KitaevCut.Renewal.Ends.Model
