import InsetJointAxis

/-!
# Interface conditions between the storage cells

At an edge only the coefficients carried in the direction of
the crossing need to agree.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

abbrev Grid := ℕ → ℕ → Cell

namespace Grid

def Links (T : Grid) (i j : ℕ) : Prop :=
  let D := T i j
  let b := D.atOffset 0 (span j + 1)
  let c := (T i (successor j)).start
  (start i = 0 → D.start.a = 0) ∧
  (start j = 0 → D.start.b = 0 ∧ D.start.c = 0 ∧ D.start.d = 0) ∧
  (D.atOffset (span i + 1) 0).a = (T (successor i) j).start.a ∧
  b.b = c.b ∧ b.c = c.c ∧ b.d = c.d

instance (T : Grid) (i j : ℕ) : Decidable (Links T i j) := by unfold Links; dsimp only;infer_instance

def row (T : Grid) (i : ℕ) :=
  (List.range 13).all fun j =>
    decide (Links T i j) && (T i j).good (start i) (start j) (span i) (span j)

def checked (T : Grid) := (List.range 13).all (T.row)

def position (T : Grid) (n m : ℕ) := (T (slot n) (slot m)).atOffset (offset n) (offset m)

def field (T : Grid) : Field :=
  ⟨fun n m => val (T.position n m).a,fun n m => (T.position n m).form⟩

variable {T : Grid}

theorem use_cell (h : T.checked = true) (n m : ℕ) :
    Links T (slot n) (slot m) ∧
      (T (slot n) (slot m)).good (start (slot n)) (start (slot m))
        (span (slot n)) (span (slot m)) = true := by
  have in_bounds (n : ℕ) : slot n ∈ List.range 13 :=
    List.mem_range.mpr (Nat.lt_succ_of_le (located n).1)
  simp only [checked,row,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h (slot n) (in_bounds n) (slot m) (in_bounds m)

theorem zeroA (h : T.checked = true) (m : ℕ) : T.field.A 0 m = 0 := by
  have h0 := (use_cell h 0 m).1.1 rfl
  change val ((T (slot 0) (slot m)).start.a + (0:ℤ)*_) = 0
  simp [h0,val]

theorem zeroB (h : T.checked = true) (n : ℕ) : T.field.B n 0 = ⟨0,0,0⟩ := by
  obtain ⟨hb,hc,hd⟩ := (use_cell h n 0).1.2.1 rfl
  change ((T (slot n) (slot 0)).atOffset (offset n) 0).form = _
  simp [Cell.atOffset,Node.form,hb,hc,hd,val]

end Grid

end
end Theory.KitaevCut.Inset.Joint
