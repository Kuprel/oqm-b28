import PairDecayRead

/-!
# A uniform estimate on the entire circle for each fixed cut and radius
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PairDecay
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {θ : ℝ}
open scoped Real
open Polynomial
variable {u : Vec n}

def Arc (P Q : ℕ[X]) (t c M : ℝ) (k : ℕ) :=
  ∀ θ : ℝ, |θ| ≤ π → 1/2 ≤ 1-c*θ^2 ∧
    ‖val t θ P - val t θ Q‖ ≤ M * (1-c*θ^2)^k

theorem arc (hn : 0 < n) (ht : 0 < t) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ k : ℕ,
      Arc (chosenEmpty n k) (chosenSingle n k) t c (M*(growth n t)^(2*k)) k ∧
      Arc (bothStarts n k) 0 t c (M*(growth n t)^(2*k)) k := by
  obtain ⟨u,hu⟩ := witness n ht
  have hpos := hu.pos (site ht n).neg (site ht n).conn
  obtain ⟨hp,ho⟩ := plain_ready ht hu
  obtain ⟨δ,hδ,hq⟩ := phase_loss hn ht
  obtain ⟨A,hA,ha⟩ := bounded hpos (fun _ => 1)
  obtain ⟨c,R,B,hc,hR,hB,h⟩ := simultaneous hp hpos ho hA hδ (show 0 < π^2 by positivity)
  let x := u (vac n)*singleSum u
  have hx : 0 ≤ x := mul_nonneg (hu.nonneg _) (singles_nonnegative hu.nonneg)
  let M := max (B*x) (R^2*x) + 1
  have hM : 0 < M := by unfold M; positivity
  refine ⟨c,M,hc,hM,fun k => ?_⟩
  have he : ∀ θ : ℝ, |θ| ≤ π → 1/2 ≤ 1-c*θ^2 ∧ 1-c*θ^2 ≤ 1 ∧
      Dom u (R*(1-c*θ^2)^k) (paths n t θ k) ∧
      Area u (B*(1-c*θ^2)^k) (paths n t θ k) (labelled n t θ k) := by
    intro θ hθ
    obtain ⟨h₁,h₂,h₃⟩ := h _ (sq_nonneg θ) (sq_le_sq.mpr (hθ.trans (le_abs_self _)))
    have hb : Dom u A (paths n t θ 0) := by
      intro i
      simpa [paths,normalized,half] using ha i
    have hw : labelled n t θ 0 = 0 := by
      funext i; simp [labelled,normalized,pick]
    exact ⟨h₁,h₂,h₃ _ _ _ _ (phase_control ht n θ) (select_control ht n θ)
      (hq θ hθ) hb hw (paths_step n t θ) (labelled_step n t θ) k⟩
  have hG := growth_pos ht n
  constructor
  · intro θ hθ
    obtain ⟨hr,_,_,hh⟩ := he θ hθ
    refine ⟨hr,(difference ht hh).trans ?_⟩
    have hu' : B*x ≤ M := (le_max_left _ _).trans (le_add_of_nonneg_right one_pos.le)
    have hr₀ : 0 < 1-c*θ^2 := by linarith
    have hh' := mul_le_mul_of_nonneg_right hu'
      (show 0 ≤ (growth n t)^(2*k)*(1-c*θ^2)^k by positivity)
    unfold x at hh'
    linarith only [hh']
  intro θ hθ
  obtain ⟨hr,hr',hh,_⟩ := he θ hθ
  rw [map_zero,sub_zero]
  refine ⟨hr,(pairs ht hh).trans ?_⟩
  have hu' : R^2*x ≤ M := (le_max_right _ _).trans (le_add_of_nonneg_right one_pos.le)
  have hr₀ : 0 < 1-c*θ^2 := by linarith
  have hj := mul_le_of_le_one_right (pow_pos hr₀ k).le (show (1-c*θ^2)^k ≤ 1 from pow_le_one₀ hr₀.le hr')
  have hh' := mul_le_mul hu' hj (by positivity) hM.le
  have hq' := mul_le_mul_of_nonneg_right hh' (pow_pos hG (2*k)).le
  unfold x at hq'
  linarith only [hq']

end
end Theory.KitaevCut.PairDecay
