import RenewalFormData

/-!
# A quadratic certificate for a series on binary words

A state is advanced once per bit, starting at the left of the word.
The terminal value is an amplitude. A nonnegative supersolution for
the squared output controls all lengths at once.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Machine
open Filter Topology Finset
noncomputable section

variable {E : Type} (T : Bool → E → E)

def walk (z : E) (w : Word) : E := w.foldl (fun v i => T i v) z
def series (b : E → ℝ) (z : E) : Series := fun w => b (walk T z w)

@[simp] theorem walk_nil (z : E) : walk T z [] = z := rfl
@[simp] theorem walk_cons (i : Bool) (z : E) (w : Word) :
    walk T z (i :: w) = walk T (T i z) w := rfl

theorem walk_append (z : E) (u v : Word) :
    walk T z (u++v) = walk T (walk T z u) v := List.foldl_append

@[simp] theorem series_nil (b : E → ℝ) (z : E) : series T b z [] = b z := rfl

@[simp] theorem series_head (b : E → ℝ) (z : E) (i : Bool) :
    tailAt i (series T b z) = series T b (T i z) := rfl

theorem identify (b : E → ℝ) (F : E → Series)
    (h0 : ∀ z, F z [] = b z) (ht : ∀ i z, tailAt i (F z) = F (T i z)) (z : E) :
    series T b z = F z := by
  funext w
  induction w generalizing z with
  | nil => exact (h0 z).symm
  | cons i w ih => exact (ih (T i z)).trans (congrFun (ht i z).symm w)

def push (r : ℝ) (X : E → ℝ) (z : E) := r^2 * (X (T false z) + X (T true z))

structure Storage (r : ℝ) (b X : E → ℝ) : Prop where
  nn : ∀ z, 0 ≤ X z
  step : ∀ z, b z ^ 2 + push T r X z ≤ X z

variable {T} {r K : ℝ} {b X : E → ℝ}

theorem Storage.prefixes (h : Storage T r b X) (j : ℕ) (z : E) :
    ∑ n ∈ range j, (r^n * size n (series T b z))^2 ≤ X z := by
  induction j generalizing z with
  | zero => simpa using h.nn z
  | succ j ih =>
    rw [sum_range_succ', pow_zero, one_mul, size_sq, mass_zero, series_nil]
    have hb := mul_le_mul_of_nonneg_left (add_le_add (ih (T false z)) (ih (T true z)))
      (sq_nonneg r)
    apply le_trans _ (h.step z)
    rw [add_comm, push]
    apply add_le_add_right
    apply le_trans _ hb
    rw [← sum_add_distrib, Finset.mul_sum]
    refine sum_le_sum fun n _ => ?_
    simp only [mul_pow, size_sq, mass_succ, series_head]
    exact le_of_eq (by ring)

theorem Storage.output (h : Storage T r b X) {z : E} (hk : 0 ≤ K) (hz : X z ≤ K^2) :
    AtMost r K (series T b z) := by
  refine ⟨hk, fun S => ?_⟩
  let j := S.sup id+1
  exact le_trans (sum_le_sum_of_subset_of_nonneg
    (show S ⊆ range j from fun n hn => mem_range.mpr
      (Nat.lt_succ_of_le (le_sup (f := id) hn))) (fun _ _ _ => sq_nonneg _))
    ((h.prefixes j z).trans hz)

theorem Storage.weighted (h : Storage T r b X) (z : E) : Weighted r (series T b z) :=
  (h.output (Real.sqrt_nonneg (X z)) (Real.sq_sqrt (h.nn z)).symm.le).weighted

/-- A column has a bounded energy certificate at this radius. -/
def Certified (r : ℝ) (T : Bool → E → E) (b : E → ℝ) := ∃ X, Storage T r b X

theorem Certified.weighted (h : Certified r T b) (z : E) : Weighted r (series T b z) := by
  obtain ⟨_,hh⟩ := h
  exact hh.weighted z

end
end Theory.KitaevCut.Renewal.Machine
