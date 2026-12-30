import InsetWindowSteps

/-!
# Existence of a solution by Newton iteration

The hypotheses concern one starting series, its linearized equation and
the mixed and quadratic estimates. The arguments from those inequalities
to existence take place in Lean. No approximate inverse for a later
iterate is part of the input.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Newton.Window
open Filter Topology Set
noncomputable section

/-- The analytic estimates needed at one parameter. -/
structure Data (e M N B R K : ℝ) (V : Series) : Prop where
  even : grade V = V
  empty : V [] = e/2
  size : AtMost (Thirds.radius 0) K V
  residual : AtMost (Thirds.radius 0) R (G e V)
  upper : SolvesAt e (Thirds.radius 0) N V
  inner : ∀ j, SolvesAt e (Thirds.radius (j+1)) (M * factor j) V
  products : SplitBounds e B
  big : 1 ≤ M
  split : 1 ≤ B
  start : M*N*B*32*R ≤ 0.268

private structure Ready (e M B K : ℝ) (V : Series) (j : ℕ) (W u : Series) : Prop where
  even : grade W = W
  empty : W [] = e/2
  size : AtMost (Thirds.radius j) (K+total j) W
  change : ∀ k, j ≤ k → DeltaAt e (Thirds.radius (k+1)) (2*0.867*total j/M) V W
  step : Step u
  correction : AtMost (Thirds.radius j) (increment M B j) u
  solved : G e W + derivG e W u = 0

variable {e M N B R K : ℝ} {V W u : Series} {j : ℕ}

namespace Data

variable (h : Data e M N B R K V)

include h

theorem M_pos : 0 < M := lt_of_lt_of_le (by norm_num) h.big

theorem B_pos : 0 < B := lt_of_lt_of_le (by norm_num) h.split

private theorem first : ∃ u, Ready e M B K V 0 V u := by
  obtain ⟨u, hu, bu, eq⟩ := h.upper _ _ (G_odd e h.even) h.residual
  exact ⟨u, h.even, h.empty, by simpa [total] using h.size,
    fun k _ => by simpa [total] using DeltaAt.refl e (Thirds.radius (k+1)) V, hu,
    bu.enlarge (initial_step h.M_pos h.B_pos h.start), eq⟩

private theorem updated_size (s : Ready e M B K V j W u) :
    AtMost (Thirds.radius (j+1)) (K+total (j+1)) (W+u) := by
  apply ((s.size.add s.correction (Thirds.radius_pos j)).restrict (Thirds.radius_pos _)
    (Thirds.radius_lt j).le).enlarge
  rw [total_succ, ← add_assoc]
  exact add_le_add_right (increment_le h.big h.split _) _

private theorem updated_change (s : Ready e M B K V j W u) (k : ℕ) (hk : j ≤ k) :
    DeltaAt e (Thirds.radius (k+1)) (2*0.867*total j/M + 2*Thirds.discount j k*x j/M) V (W+u) := by
  exact (s.change k hk).trans (change_bound h.products h.M_pos h.B_pos hk
    (s.size.weighted.decay (Thirds.radius_one j)) s.step s.correction) (Thirds.radius_pos _)

private theorem new_residual (s : Ready e M B K V j W u) :
    AtMost (Thirds.radius (j+1)) (remainder M B j) (G e (W+u)) := by
  rw [taylor e (s.size.weighted.decay (Thirds.radius_one _))
    (s.correction.weighted.decay (Thirds.radius_one _)), s.solved, zero_add]
  exact remainder_bound h.products s.step s.correction

private theorem advance (s : Ready e M B K V j W u) :
    ∃ v, Ready e M B K V (j+1) (W+u) v := by
  have hw : grade (W+u) = W+u := by rw [grade_add, s.even, s.step.even]
  have hd : DeltaAt e (Thirds.radius (j+1)) (loss j/M) V (W+u) := by
    apply (h.updated_change s j le_rfl).enlarge
    simp only [loss, Thirds.discount, ↓reduceIte]
    exact le_of_eq (by ring)
  have hi := (h.inner j).perturb (Thirds.radius_one _)
    (mul_pos h.M_pos (factor_pos j)).le (div_pos (loss_pos _) h.M_pos).le
    hw (h.updated_size s) hd (safe_scaled h.M_pos j)
  obtain ⟨v,hv,bv,eq⟩ := hi _ _ (G_odd e hw) (h.new_residual s)
  refine ⟨v, hw, by rw [Pi.add_apply, s.empty, s.step.empty, add_zero],
    h.updated_size s, ?_, hv, bv.enlarge (budget h.M_pos h.B_pos j), eq⟩
  intro k hk
  apply (h.updated_change s k (by omega)).enlarge
  have hne : j ≠ k := by omega
  simp only [total_succ, Thirds.discount, hne, ↓reduceIte]
  exact le_of_eq (by ring)

private theorem iterations (j : ℕ) : ∃ W u, Ready e M B K V j W u := by
  induction j with
  | zero => exact ⟨_, h.first⟩
  | succ j ih =>
    obtain ⟨W, u, hs⟩ := ih
    exact ⟨_, h.advance hs⟩

theorem solution : HasSolution e := by
  choose A U hA using h.iterations
  apply solution_of_approx (F := fun j => A j + U j) (K := K+0.522)
    (by norm_num : (1:ℝ) < 1.01175)
  · intro j
    apply AtMost.within
    apply ((h.updated_size (hA j)).restrict (by norm_num) (Thirds.radius_gt _).le).enlarge
    rw [total_succ]
    linarith [x_total j]
  · intro j
    rw [grade_add, (hA j).even, (hA j).step.even]
  · intro j
    rw [Pi.add_apply, (hA j).empty, (hA j).step.empty, add_zero]
  · exact AtMost.small (by norm_num : (1:ℝ) < 1.01175) (fun j => h.new_residual (hA j))
      (fun j => (Thirds.radius_gt (j+1)).le) (remainder_limit h.big h.split)

end Data
end
end Theory.KitaevCut.Inset.Newton.Window
