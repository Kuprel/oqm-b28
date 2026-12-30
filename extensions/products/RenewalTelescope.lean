import RenewalRunAction

/-!
# Summing the local storage estimates

Within each level, only words starting with zero contribute storage.
This yields a telescoping sum over all levels up to a cutoff. A finite
input has zero storage sufficiently far out.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Storage
open Finset Separator Lengths
noncomputable section

variable {s e g b : ℝ} {f : Series} {V : ℕ → Form} {i : Bool}

theorem sum_level (F : Series) (n : ℕ) :
    ∑ w ∈ level n, F w = ∑ v : Cube n, F (word n v) := by
  rw [level, sum_image (word_injective n).injOn]

theorem sum_next (Z : Series) (h : ∀ w, initial w = 0 → Z w = 0) (n : ℕ) :
    ∑ w ∈ level (n+1), Z w = ∑ w ∈ level n, Z (false::w) := by
  rw [sum_level, sum_level (fun w => Z (false::w))]
  change (∑ v : Cube n ⊕ Cube n, Z (word (n+1) v)) = _
  rw [Fintype.sum_sum_type]
  simp only [word, fun w => h (true :: w) rfl, sum_const_zero, add_zero]

theorem telescope (Z : Series) (h : ∀ w, initial w = 0 → Z w = 0) (n : ℕ) :
    ∑ w ∈ levels (range n), (Z (false::w)-Z w) = ∑ w ∈ level n, Z w := by
  rw [levels, sum_biUnion (levels_disjoint _)]
  induction n with
  | zero =>
    rw [sum_range_zero, sum_level]
    simp only [word, h [] rfl, sum_const_zero]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_sub_distrib, sum_next Z h n]
    abel

theorem clear_tail {N : ℕ} (hf : ∀ w : Word, N ≤ w.length → f w = 0)
    (V : ℕ → Form) (s : ℝ) (w : Word) (hw : N < w.length) : stored V s f w = 0 := by
  have hl : leftRun f w = 0 := by
    unfold leftRun run front
    refine (tsum_congr (g := fun _ : ℕ => (0:ℝ)) ?_).trans (by simp)
    intro k
    apply hf
    simp
    omega
  have hp : prior s f w = 0 := by
    cases w with
    | nil => rfl
    | cons i w =>
      rw [List.length_cons] at hw
      cases i
      · simp [prior, dataAt, hf w (by omega)]
      · rfl
  simp [stored, dataAt, Form.value, hl, hp]

theorem Certificate.finite (h : Certificate i e s g V) (hs : 1 < s)
    (hg : 0 ≤ g) (hb : AtMost s b f)
    {N : ℕ} (hf : ∀ w : Word, N ≤ w.length → f w = 0) :
    RunBall s (g*b) (applyRun i e f) := by
  refine ⟨mul_nonneg hg hb.nonneg, fun W => ?_⟩
  let m := W.sup List.length + N + 1
  let Y := levels (range m)
  let Z := stored V s f
  have hin : W ⊆ Y := by
    intro w hw
    apply mem_levels.mpr
    rw [mem_range]
    have := Finset.le_sup (f := List.length) hw
    unfold m
    omega
  have hz : ∑ w ∈ Y, (Z (false::w)-Z w) = 0 := by
    rw [show Y = levels (range m) by rfl, telescope Z (fun w hw => h.clear w hw f)]
    apply sum_eq_zero
    intro w hw
    apply clear_tail hf
    rw [mem_level.mp hw]
    unfold m
    omega
  apply (sum_le_sum_of_subset_of_nonneg (f := fun w =>
    point s (applyRun i e f) w / weight (initial w)) hin
    (fun w _ _ => div_nonneg (point_nonneg _ _ _) (weight_pos _).le)).trans
  calc
    _ ≤ ∑ w ∈ Y, (g^2 * point s f w + (Z (false::w)-Z w)) := by
      apply sum_le_sum
      intro w _
      rw [← add_sub_assoc]
      exact h.step (by linarith) (hb.weighted.decay hs) _
    _ ≤ _ := by
      rw [sum_add_distrib, hz, add_zero, ← Finset.mul_sum, mul_pow]
      exact mul_le_mul_of_nonneg_left (hb.words Y) (sq_nonneg _)

end
end Theory.KitaevCut.Renewal.Storage
