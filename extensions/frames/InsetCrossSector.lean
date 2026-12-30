import InsetCrossColumns

/-!
# Restriction to the two parity sectors

The smaller model supplies its two bases and three multiplier weights.
It need not satisfy the boundary inequalities on its own.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Theory.KitaevCut.Inset.Ends.Project
open Matrix Galerkin Transfer Finset
open scoped Kronecker
noncomputable section

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
variable {m : Model I J} {k : Model X Y} {c : Row}
variable {P : Matrix I X ℝ} {N : Matrix J Y ℝ}

def part (m : Model I J) (k : Model X Y) (P : Matrix I X ℝ) (N : Matrix J Y ℝ)
    (s : ℝ) : Matrix (m.Slot s) (k.Slot s) ℝ :=
  (P ⊗ₖ N).submatrix Subtype.val Subtype.val

theorem restrict_sum {H : Type} [Fintype H] {G : Type} [AddCommMonoid G]
    (p : H → Prop) [Fintype (Subtype p)] (f : H → G) (h : ∀ i, ¬p i → f i = 0) :
    ∑ i, f i = ∑ i : Subtype p, f i.val := by
  classical
  convert Fintype.sum_subtype_add_sum_subtype p f |>.symm using 1
  have z : ∑ i : {i // ¬p i}, f i.val = 0 := sum_eq_zero fun i _ => h i.val i.property
  rw [z,add_zero]
  congr
  exact Subsingleton.elim _ _

theorem matching (p : Frame m.data.a k.data.a P) (q : Frame m.data.b k.data.b N)
    (s : ℝ) (i : I × J) (x : X × Y) (h : (P ⊗ₖ N) i x ≠ 0) :
    m.retained s i ↔ k.retained s x := by
  change P i.1 x.1 * N i.2 x.2 ≠ 0 at h
  rw [Model.retained,Model.retained,p.tag _ _ (left_ne_zero_of_mul h),
    q.tag _ _ (right_ne_zero_of_mul h)]

theorem chosen (p : Frame m.data.a k.data.a P) (q : Frame m.data.b k.data.b N)
    (r s : ℝ) (x : k.Slot s) :
    k.cols r s x = build (m.cols r s) (fun i => part m k P N s i x) := by
  rw [Model.cols,columns p q,build]
  apply restrict_sum (m.retained s)
  intro i h
  have z : (P ⊗ₖ N) i x.val = 0 := by
    by_contra hn
    exact h ((matching p q s i x.val hn).mpr x.property)
  rw [z,zero_smul]

variable [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]

theorem part_gram (p : Frame m.data.a k.data.a P) (q : Frame m.data.b k.data.b N)
    (h : m.Valid c) (hu : k.data.a.Stable) (hv : k.data.b.Stable)
    (d : m.Solves) (t : k.Solves) (s : ℝ) :
    pull (part m k P N s) (m.sector d s) = k.sector t s := by
  have hr : (1:ℝ) ≠ 0 := by norm_num
  have hp (i : m.Slot s) : Weighted 1 (m.cols 1 s i) :=
    covector_weight (h.leftStable.margin true) (h.rightStable.margin false) (by norm_num) i.val
  have ek : gram 1 (k.cols 1 s) = k.sector t s := by
    rw [Model.sector,← t.exact_gram hu hv hr]
    rfl
  rw [← h.sector_eq d hr,← gram_build (by norm_num) hp,← ek]
  exact congrArg (gram 1) (funext fun x => (chosen p q 1 s x).symm)

end
end Theory.KitaevCut.Inset.Ends.Project
