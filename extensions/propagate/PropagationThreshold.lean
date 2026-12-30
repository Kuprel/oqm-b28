import PropagationFront

/-!
# Explicit thresholds for a fixed block

Iterating the quadratic inequality backwards gives a sufficient
threshold for the normalized first response. It is independent of
the chain length and the new coefficient.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Propagation
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {u : Cube n → ℝ}

theorem allowance_pos (ht : 0 < t) (m : ℕ) : 0 < allowance t (m+2) := by
  unfold allowance cost
  positivity

theorem response_quadratic (ht : 0 < t) (hr : 0 < r) (hrt : r ≤ t)
    (hs : 0 ≤ s) (hu : Good (charge t r n) u s) (hi : i+3 < n) :
    t^2 * response t r s u (i+1) ^ 2 ≤
      2 * allowance t (i+2) * response t r s u i := by
  have hp := allowance_pos ht i
  have hz := response_nonneg ht hr hs hu (i+1)
  have a := response_step ht hr hrt hs hu hi
    (div_nonneg (mul_nonneg ht.le hz) hp.le)
  field_simp at a
  linarith only [a]

def shrink (t : ℝ) (m : ℕ) (y : ℝ) :=
  min y (t^2 * y^2 / (2 * allowance t (m+2)))

noncomputable def threshold (t : ℝ) : ℕ → ℝ → ℝ
  | 0,y => y
  | m+1,y => threshold t m (shrink t m y)

theorem shrink_pos (ht : 0 < t) (m : ℕ) (hy : 0 < y) : 0 < shrink t m y := by
  have := allowance_pos ht m
  unfold shrink
  positivity

theorem threshold_pos (ht : 0 < t) (m : ℕ) (hy : 0 < y) : 0 < threshold t m y := by
  induction m generalizing y with
  | zero => exact hy
  | succ m ih => exact ih (shrink_pos ht m hy)

theorem response_small (ht : 0 < t) (hr : 0 < r) (hrt : r ≤ t)
    (hs : 0 ≤ s) (hu : Good (charge t r n) u s)
    (hm : m+2 < n) (hy : 0 < y)
    (h : response t r s u 0 ≤ threshold t m y) :
    ∀ i ≤ m, response t r s u i ≤ y := by
  induction m generalizing y with
  | zero =>
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact h
  | succ m ih =>
    have k := ih (by omega) (shrink_pos ht m hy) h
    intro i hi
    rcases hi.eq_or_lt with e|e
    · subst i
      have a := response_quadratic ht hr hrt hs hu (show m+3 < n by omega)
      have b := (le_min_iff.mp (show response t r s u m ≤
        min y (t^2 * y^2 / (2 * allowance t (m+2))) from k m le_rfl)).2
      have hp := allowance_pos ht m
      have c := (le_div_iff₀ (by positivity : 0 < 2*allowance t (m+2))).mp b
      have d : response t r s u (m+1) ^ 2 ≤ y^2 :=
        (mul_le_mul_iff_right₀ (by positivity : 0 < t^2)).mp (by linarith only [a,c])
      nlinarith only [d,hy]
    exact (k i (by omega)).trans (min_le_left _ _)

end
end Theory.KitaevCut.Propagation
