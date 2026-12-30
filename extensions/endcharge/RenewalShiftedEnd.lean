import RenewalChargeAndEnds

/-!
# Removing the left shift from the derivative pairing

For an even input, a perturbation represented as two lists is allowed
to include the negative left shift. The two occurrences of that
shift then cancel in the required quadratic form.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {m : Model I J} {r e s : ℝ} {u V : Series} {c : Row} {n : ℕ}

def Model.leftValue (m : Model I J) (u : Series) :=
  ∑ k : I × I, m.Y k.2 k.1 • (m.data.a.col true k.1 ⋆ᵣ peel false (m.data.a.col true k.2) u)

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem Model.left_coord (m : Model I J) (hu : Stops n u) (hr : r ≠ 0) :
    coord r ((m.left r).act u) = m.leftValue (coord r u) := by
  rw [Model.left,leftOp,act_sum,mask_open,mask_open,coord_finite]
  exact Finset.sum_congr rfl (fun k _ => scaled_left hu hr _ _ k)

theorem Model.Valid.left_fast (hm : m.Valid c) (hu : Stops n u) :
    Fast (m.leftValue u) := by
  apply Fast.finite_sum
  intro k
  exact (Fast.cat (hm.leftStable.margin true _) (hu.peeling _ _).fast).scaled _

omit [DecidableEq I] [DecidableEq J] in
theorem Model.action_coord (m : Model I J) (hu : Stops n u)
    (h0 : u [] = 0) (hr : r ≠ 0) :
    coord r ((m.action r).act u) =
      mask cutGate (tiles m.data.a m.data.b (tensors m.Y m.data.base) m.correction (coord r u)) :=
  mult_output hu h0 hr _ _ _ _

theorem shift_cancel {f g h : Series} (hf : Fast f) (hg : Fast g) (hh : Fast h) (η : ℝ) :
    pair 1 f (g + η • h) - η * pair 1 f h = pair 1 f g := by
  rw [pair_add hf.finite hg.finite (hh.scaled _).finite,pair_scale,add_sub_cancel_right]

variable {K L A B : Type} [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
variable [Fintype A] [Fintype B] {l : A → Substitution} {h : B → Substitution}

def Model.Displays (m : Model I J) (e r : ℝ) (c : Row) (V : Series)
    (l : A → Substitution) (h : B → Substitution) : Prop :=
  ∀ {n : ℕ} {u : Series}, Stops n u → Step u → coord r (derivG e V u) =
    plus e (coord r u) + boundaryAct l h (coord r u) + c.η • m.leftValue (coord r u)

theorem Model.Valid.even_value (hm : m.Valid c) (hr : r ≠ 0)
    (ho : opposite m.data.a.tag (tensors m.Y m.data.base))
    (x : Realization false l m.data.b K) (y : Realization true h m.data.a L)
    (hd : m.Displays e r c V l h) (hu : Stops n u) (hs : Step u) :
    pair r ((m.action r).act u) (derivG e V u) -
    c.η * pair r ((m.action r).act u) ((m.left r).act u) =
    fullValue x y (tensors m.Y m.data.base) m.correction e 1 (coord r u) := by
  have hw := weighted_stop hu r
  have hg := (hw.plus e).fast.add (boundary_fast x.good y.good hw)
  have hp : Pure 1 u := by simp [Pure,hs.even]
  rw [← pair_coord,← pair_coord r ((m.action r).act u) ((m.left r).act u),
    m.action_coord hu hs.empty hr,m.left_coord hu hr,hd hu hs,
    shift_cancel (tiles_fast hm.leftStable hm.rightStable hw _ _).cut hg (hm.left_fast hw)]
  exact full_value x y hm.leftStable hm.rightStable hm.forms.left hw (hp.weight r)
    (tensors_sym hm.first hm.second) ho _ _

end
end Theory.KitaevCut.Renewal.Ends
