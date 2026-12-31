import DriftCounts

/-!
# Limit of the difference of the numbers of forward marks
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Drift
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Vec n} {d : ℝ}

theorem read_pairs (ht : 0 < t) (hu : Good (D t n) u s) :
    Tendsto (fun k : ℕ => singleSum (step n t s ^ k *ᵥ free n) * record (step n t s ^ k))
      atTop (𝓝 (odds u * record (project u)^2)) := by
  have hc : Continuous (fun A : Mat n => A *ᵥ free n) :=
    continuous_id.matrix_mulVec continuous_const
  have h := ((single_limit.comp hc).tendsto _).comp (step_limit ht hu)
  have h1 := ((record_cont n).tendsto _).comp (step_limit ht hu)
  have he : singleSum (project u *ᵥ free n) = odds u * record (project u) := by
    rw [odds,record,project_act,single_scale,Pi.smul_apply,smul_eq_mul]
    have h0 := hu.pos (site ht n).neg (site ht n).conn (vac n)
    field_simp
  simpa only [Function.comp_def,he,mul_assoc,sq] using h.mul h1

theorem signal_limit (ht : 0 < t) (hu : Good (D t n) u s) (d : ℝ) :
    Tendsto (fun k : ℕ => 2 * ((lead n t s)⁻¹ ^ k)^2 * signal n k d t) atTop
      (𝓝 ((u ⬝ᵥ (direction n *ᵥ u) - 1 + 2*d*odds u) * record (project u)^2)) := by
  simp only [signed_identity]
  have h := (odds_limit ht hu).add ((read_pairs ht hu).const_mul (2*d))
  simpa only [add_mul,mul_assoc] using h

theorem eventual_deficit (ht : 0 < t) (hu : Good (D t n) u s)
    (hs : u ⬝ᵥ (direction n *ᵥ u) - 1 + 2*d*odds u < 0) :
    ∀ᶠ k in atTop, signal n k d t < 0 := by
  have h := mul_neg_of_neg_of_pos hs (sq_pos_of_pos (start_pos ht hu))
  filter_upwards [(signal_limit ht hu d).eventually (gt_mem_nhds h)] with k hk
  exact neg_of_mul_neg_right hk (by positivity)

end
end Theory.KitaevCut.Drift
