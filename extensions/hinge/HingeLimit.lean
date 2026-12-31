import HingeInversion

/-!
# The midpoint sign for long paths
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Hinge
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u v : Vec n}

def free (n : ℕ) : Vec n := fun _ => 1

theorem free_pos (ht : 0 < t) (hu : Good (D t n) u s) : 0 < u ⬝ᵥ free n := by
  apply Finset.sum_pos _ univ_nonempty
  intro i _
  exact mul_pos (hu.pos (site ht n).neg (site ht n).conn i) one_pos

theorem free_limit (ht : 0 < t) (hu : Good (D t n) u s) :
    Tendsto (fun k : ℕ => ((1+radius n t s)⁻¹ ^ (2*k)) • vector t n (2*k))
      atTop (𝓝 ((u ⬝ᵥ free n) • u)) := by
  have hc := radius_nonneg ht hu
  have h := tendsto_even (hu.pos (site ht n).neg (site ht n).conn)
    (stay_nonneg (layer_nonneg ht.le) hc) (stay_symm (layer_symm ht n) _)
    ((stay_iff hc).mpr (layer_mode ht hu)) (free n)
  rw [end_projection ht hu] at h
  simp only [stay,smul_pow,smul_mulVec] at h
  exact h

theorem signal_limit (ht : 0 < t) (hu : Good (D t n) u s) :
    Tendsto (fun k : ℕ => ((1+radius n t s)⁻¹ ^ (2*k))^2 * signal t (vector t n (2*k)))
      atTop (𝓝 ((u ⬝ᵥ free n)^2 * (s * (u ⬝ᵥ (T n *ᵥ u))))) := by
  have h := ((signal_continuous n t).tendsto _).comp (free_limit ht hu)
  simpa only [Function.comp_def,signal_smul,signal_eq ht hu] using h

theorem long_pos (ht : 0 < t) (hu : Good (D t n) u s) (hs : 0 < s) :
    ∀ᶠ k in atTop, 0 < signal t (vector t n (2*k)) := by
  have he := mul_pos (pow_pos (free_pos ht hu) 2) (mul_pos hs (flipped_pos ht hu))
  filter_upwards [(signal_limit ht hu).eventually (Ioi_mem_nhds he)] with k hk
  exact pos_of_mul_pos_right hk (sq_nonneg _)

theorem long_neg (ht : 0 < t) (hu : Good (D t n) u s) (hs : s < 0) :
    ∀ᶠ k in atTop, signal t (vector t n (2*k)) < 0 := by
  have he := mul_neg_of_pos_of_neg (pow_pos (free_pos ht hu) 2)
    (mul_neg_of_neg_of_pos hs (flipped_pos ht hu))
  filter_upwards [(signal_limit ht hu).eventually (Iio_mem_nhds he)] with k hk
  exact neg_of_mul_neg_right hk (sq_nonneg _)

end
end Theory.KitaevCut.Hinge
