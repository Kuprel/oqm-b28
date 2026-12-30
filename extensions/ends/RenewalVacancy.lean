import RenewalNodeSum

/-!
# Recovering a middle coefficient

When both distinguished rows give the empty word the split matrix
recovers the input coefficient. This identifies the rank-one term
that appears in the restored lower bound.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin
noncomputable section

theorem letter_apply (w v : Word) : letter w v = if w = v then 1 else 0 := by
  induction w generalizing v with
  | nil => cases v <;> simp [letter,empty]
  | cons i w ih =>
    cases v with
    | nil => simp [letter]
    | cons j v =>
      by_cases hj : i = j <;> simp [letter,put,ih,hj,Ne.symm]

variable {n : ℕ} {h : Series}
theorem read_letter (hh : Stops n h) (w : Word) : along n h (letter w) = h w := by
  have h0 : Stops n (h * letter w) := by
    intro v hv
    simp [hh v hv]
  change nodes n (h * letter w) = _
  rw [h0.total]
  simp [letter_apply]

variable {I J : Type} [Fintype I] [Fintype J]
variable {p : I → Series} {q : J → Series} {l : Matrix Unit I ℝ} {r : Matrix Unit J ℝ}

def Reads (l : Matrix Unit I ℝ) (p : I → Series) : Prop :=
  rows l p = fun _ => empty

def unitForm (l : Matrix Unit I ℝ) := pull l (1 : Matrix Unit Unit ℝ)

omit [Fintype I] in
theorem unit_nn (l : Matrix Unit I ℝ) : (unitForm l).PosSemidef := by
  simpa only [unitForm,pull,conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.one (n := Unit) (R := ℝ)).conjTranspose_mul_mul_same l

theorem extract (hl : Reads l p) (hr : Reads r q) (hh : Stops n h) (w : Word) :
    l * split (along n h) p q w * rᵀ = Matrix.of (fun _ _ => h w) := by
  unfold Reads at hl hr
  rw [split_map_left,split_map_right,hl,hr]
  ext i j
  simp [split,Renewal.mul_empty,read_letter hh]

theorem extracted (hl : Reads l p) (hr : Reads r q) (hh : Stops n h) :
    value (split (along n h) p q) (unitForm l) (unitForm r) = fun w => h w ^ 2 := by
  funext w
  rw [value,unitForm,unitForm,box_pull,extract hl hr hh]
  simp [box,trace,Matrix.mul_apply,sq]

theorem weighted_stops {j : ℕ} {u : Series} (hu : Short j u) (t : ℝ) :
    Stops (depth j) (coord t u) := by
  intro w hw
  simp [coord,hu w hw]

end
end Theory.KitaevCut.Renewal.Ends
