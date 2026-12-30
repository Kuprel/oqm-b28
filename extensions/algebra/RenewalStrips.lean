import RenewalRuns

/-!
# The two boundary identities

The sums defining `leftRun` and `rightRun` at the empty word strip the
same all-zero strings. At every other word a single bit distinguishes
the two cases used in the respective identities.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal
noncomputable section

def leftRun (W : Series) : Series := run front W
def rightRun (e : ℝ) (W : Series) : Series := (2 : ℝ) • proj W + e • run back W

variable {W : Series} (e : ℝ)

theorem boundary_constant (W : Series) :
    rightRun e W [] - e * leftRun W [] = 2 * W [] := by
  simp [rightRun, proj, leftRun, run, front, back]

theorem strip_left (hw : Decays W) (w : Word) :
    leftRun W w = W w + leftRun W (false :: w) := by
  have h := run_summable hw (op := front) (fun k n => size_front n W k) w
  simpa [leftRun, run, front, List.replicate_succ', List.append_assoc]
    using h.tsum_eq_zero_add

theorem strip_right (hw : Decays W) (w : Word) :
    run back W w = W w + run back W (w ++ [false]) := by
  have h := run_summable hw (op := back) (fun k n => size_back n W k) w
  simpa [run, back, List.replicate_succ, List.append_assoc] using h.tsum_eq_zero_add

theorem left_identity (hw : Decays W) :
    (empty - x) ⋆ᵣ leftRun W =
    leftRun W [] • empty + y ⋆ᵣ tailAt true (leftRun W) - x ⋆ᵣ W := by
  rw [sub_mul, empty_mul, x_mul, y_mul, x_mul]
  funext w
  rcases w with _ | ⟨_ | _, w⟩
  · simp
  · simp [put, empty]
    linarith [strip_left hw w]
  · simp [put, empty, tailAt]

theorem append_bit (f : Series) (i j : Bool) (w : Word) :
    (f ⋆ᵣ put i empty) (w ++ [j]) = if j = i then f w else 0 := by
  induction w generalizing f with
  | nil => cases j <;> cases i <;> simp [mul, put, empty]
  | cons a w ih =>
    have h0 : put i empty (a :: (w ++ [j])) = 0 := by
      cases w <;> simp [put, empty]
    rw [List.cons_append, mul, h0, ih]
    simp [tailAt]

theorem right_identity (hw : Decays W) :
    rightRun e W ⋆ᵣ (empty - x) = rightRun e W [] • empty +
      stripRight (rightRun e W) ⋆ᵣ y - (e • W + (2 : ℝ) • proj W) ⋆ᵣ x := by
  rw [mul_sub, mul_empty]
  funext w
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w i _ =>
    have h0 : empty (w ++ [i]) = 0 := by cases w <;> rfl
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, x, y, append_bit, h0]
    cases i
    · have h1 : proj W (w ++ [false]) = 0 := by
        simp [proj, endOne, h0]
      simp [rightRun, h1]
      linarith [congrArg (fun z : ℝ => e*z) (strip_right hw w)]
    · simp [stripRight]

/-- The single equation for the amplitudes defining the block. -/
def G (e : ℝ) (W : Series) := equation e W (leftRun W) (rightRun e W)

theorem solves_of_G (hw : Decays W) (hp : grade W = W) (h0 : W [] = e/2)
    (hg : G e W = 0) : Solves e W (leftRun W) (rightRun e W) :=
  ⟨hp, h0, boundary_constant e W, left_identity hw, right_identity e hw, hg⟩

end
end Theory.KitaevCut.Renewal
