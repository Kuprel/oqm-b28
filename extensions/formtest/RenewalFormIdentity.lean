import RenewalFormCorrection

/-!
# The remaining identity is a difference of quadratic expressions

The two finite lists are independent of the support bound and of
the input chosen for the parity test.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Polynomial
open Matrix Galerkin Transfer
noncomputable section

variable {I J K L A B : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable [Fintype A] [Fintype B] {l : A → Substitution} {h : B → Substitution}
variable {j : ℕ} {u : Series}

def target (d : Data I J) : Expr :=
  core d.a d.b (d.K + d.γ • unitForm d.a.read) (d.H + d.δ • unitForm d.b.read) +
    correction d.a d.b d.C

theorem target_eval (hu : Short j u) (r : ℝ) (d : Data I J) :
    evaluate (depth j) (coord r u) (target d) = d.total j r u := by
  have hw : Stops (depth j) (coord r u) := weighted_stops hu r
  rw [target,map_add,core_eval hw,corr_eval,section_eq hw]
  rfl

def discrepancy (m : Model I J) (e s : ℝ)
    (x : Realization false l m.data.b K) (y : Realization true h m.data.a L)
    (d : Data I J) (S : Finset Word) :=
  target d - expanded x y (tensors m.Y m.data.base) m.correction e s S

def Vanishes (s : ℝ) (P : Expr) : Prop :=
  ∀ {n : ℕ} {u : Series}, Stops n u → Pure s u → u [] = 0 → evaluate n u P = 0

theorem reads_of_zero {m : Model I J} {s e : ℝ}
    {x : Realization false l m.data.b K} {y : Realization true h m.data.a L}
    {d : Data I J} {S : Finset Word} (r : ℝ)
    (he : Vanishes s (discrepancy m e s x y d S)) :
    m.ReadsForm e r s x y d S := by
  intro j u hu hs h0
  have hw := weighted_stops hu r
  have hv := he hw (hs.weight r) (by simp [coord,h0])
  rw [discrepancy,map_sub,target_eval hu,expanded_eval hw] at hv
  exact sub_eq_zero.mp hv

end
end Theory.KitaevCut.Renewal.Ends.Polynomial
