import InsetGuardProducts

/-!
# Two dyadic proposals for the equations at the zero transition

Entries of the initial and final vectors and the transition matrix
are stored at scale 2^84. The two proposals have scale 2^232.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.Inset.Machine.StrictRun
open Guard KitaevCheck

def coeff (x i : ℕ) : ℤ := (((x >>> (248*i)) % (2^248) : ℕ) : ℤ) - 2^247

structure Trial where
  row : ℕ
  col : ℕ
  mass : ℤ

def zero (s : Dyadic.Data) (i j : ℕ) : ℤ :=
  if s.odd i = s.odd j then Dyadic.digit (s.rows i) j else 0

def rowError (s : Dyadic.Data) (n : ℕ) (t : Trial) (i : ℕ) : ℤ :=
  (2^84 * coeff t.row i - total (fun j => coeff t.row j * zero s j i) n) *
  (200000 * t.mass) - 12766 * 2^400 * s.selected s.initial i

def colError (s : Dyadic.Data) (n : ℕ) (t : Trial) (i : ℕ) : ℤ :=
  2^84 * coeff t.col i - total (fun j => zero s i j * coeff t.col j) n -
    2^232 * s.selected s.terminal i

def check (s : Dyadic.Data) (n : ℕ) (t : Trial) (i : ℕ) : Bool :=
  decide ((rowError s n t i).natAbs ≤ 2^95 * (200000 * t.mass.natAbs)) &&
  decide ((colError s n t i).natAbs ≤ 2^95) &&
  decide ((coeff t.row i).natAbs ≤ 2^238) &&
  decide ((coeff t.col i).natAbs ≤ 2^238) &&
  decide ((s.selected s.initial i).natAbs ≤ 2^84) &&
  decide ((s.selected s.terminal i).natAbs ≤ 2^84)

structure Checked (s : Dyadic.Data) (n : ℕ) (t : Trial) : Prop where
  mass : s.tally n = t.mass
  lower : 2^164 < t.mass
  entries : ∀ i < n, check s n t i = true

variable {s : Dyadic.Data} {n : ℕ} {t : Trial}

theorem Checked.pos (h : Checked s n t) : 0 < t.mass :=
  lt_trans (by decide : (0:ℤ)<2^164) h.lower

theorem Checked.tests (h : Checked s n t) (i : Fin n) :
    ((((rowError s n t i).natAbs ≤ 2^95 * (200000 * t.mass.natAbs) ∧
     (colError s n t i).natAbs ≤ 2^95) ∧ (coeff t.row i).natAbs ≤ 2^238) ∧
     (coeff t.col i).natAbs ≤ 2^238) ∧
    (s.selected s.initial i).natAbs ≤ 2^84 ∧
    (s.selected s.terminal i).natAbs ≤ 2^84 := by
  have H := h.entries _ i.isLt
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at H
  exact ⟨H.1.1,H.1.2,H.2⟩

end Theory.KitaevCut.Inset.Machine.StrictRun
