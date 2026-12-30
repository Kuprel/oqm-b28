import RenewalProductError

/-!
# Selecting the rectangular overlap block

For an even input only pairs of equal signs occur in its center
matrix. Retain the opposite signs for the output of the error.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} {r : ℝ} {u v : Series} {n : ℕ}

theorem Stops.increase (hu : Stops n u) {k : ℕ} (h : n ≤ k) : Stops k u :=
  fun w hw => hu w (le_trans h hw)

theorem stop_letter (w : Word) : Stops (w.length+1) (letter w) := by
  intro t ht
  have h : w ≠ t := fun he => by subst t; omega
  simp [letter_apply,h]

theorem pair_letter (r : ℝ) (w : Word) (f : Series) :
    pair r (letter w) f = r^w.length * coord r f w := by
  simp [pair,letter_apply,coord]

theorem by_pair (hr : r ≠ 0) {f g : Series} (n : ℕ)
    (h : ∀ {k : ℕ} {v : Series}, n ≤ k → Stops k v → pair r v f = pair r v g) : f = g := by
  funext w
  let k := max n (w.length+1)
  have he := h (k := k) (le_max_left _ _) ((stop_letter w).increase (le_max_right _ _))
  rw [pair_letter,pair_letter,coord,coord] at he
  exact mul_left_cancel₀ (pow_ne_zero _ hr) (mul_left_cancel₀ (pow_ne_zero _ hr) he)

variable [Fintype I] [Fintype J]

theorem sum_select (test : I → Prop) [Fintype (Subtype test)] (f : I → ℝ)
    (hz : ∀ i, ¬test i → f i = 0) : ∑ i, f i = ∑ i : Subtype test, f i.val := by
  classical
  let S := Finset.univ.filter test
  have hm (i : I) : i ∈ S ↔ test i := by simp [S]
  rw [← Finset.sum_subtype S hm]
  exact (Fintype.sum_subset (fun i hi => (hm i).mpr (Classical.byContradiction fun h => hi (hz i h)))).symm

theorem pair_through (hv : Stops n v) (r : ℝ) (u : Series) (p : I → Series) (q : J → Series)
    (B : Matrix J I ℝ) :
    pair r v (build q (B *ᵥ takeInner r p u)) =
      ∑ x, ∑ y, B x y * (pair r (q x) v * pair r (p y) u) := by
  rw [build,pair_sum_short hv]
  apply Finset.sum_congr rfl
  intro i _
  rw [pair_scale,Matrix.mulVec,dotProduct,Finset.sum_mul,pair_comm v]
  apply Finset.sum_congr rfl
  intro j _
  rw [takeInner]
  ring

namespace Model

def retained (m : Model I J) (s : ℝ) (x : I × J) :=
  m.data.a.tag x.1 * m.data.b.tag x.2 = s

abbrev Slot (m : Model I J) (s : ℝ) := {x // m.retained s x}

instance slotFintype {m : Model I J} {s : ℝ} : Fintype (Slot m s) := by
  classical
  unfold Slot
  exact Subtype.fintype _

def cols (m : Model I J) (r s : ℝ) (i : m.Slot s) :=
  covector r (m.data.a.col true) (m.data.b.col false) i.val

variable [DecidableEq I] [DecidableEq J] {m : Model I J} {c : Row}

def rectangular (m : Model I J) : Matrix (m.Slot (-1)) (m.Slot 1) ℝ :=
  m.overlap.submatrix Subtype.val Subtype.val

def Supported (m : Model I J) : Prop :=
  ∀ x y, m.retained 1 y → ¬m.retained (-1) x → m.overlap x y = 0

theorem Valid.support (h : m.Valid c) (hs : Step u) (r : ℝ) (n : ℕ) (y : I × J)
    (hy : ¬m.retained 1 y) :
    splitAt n r (m.data.a.col true) (m.data.b.col false) u y [] = 0 := by
  have hp : Pure 1 u := by simp [Pure,hs.even]
  have he := sector (h.forms.left.pure true) (h.forms.right.pure false) (hp.weight r) n []
  simp only [sign,mul_one] at he
  exact not_ne_iff.mp (mt (he y.1 y.2) hy)

end Model
end
end Theory.KitaevCut.Renewal.Ends
