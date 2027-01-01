import MovingProfile

/-!
# Uniform convergence of the conditioned excess on compact intervals
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Moving
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

open Cluster
variable {S : Set ℝ}

/-- Convergence of the conditional excess is uniform on every compact subset of (0,1). -/
theorem uniform (hn : 0 < n) (hc : IsCompact S) (hs : S ⊆ Ioo (0:ℝ) 1)
    (hε : 0 < d) :
    ∀ᶠ k in atTop, ∀ i, portion k i ∈ S →
      0 < count n k i ∧ |bias n k i - profile n (portion k i)| < d := by
  let F := fun k i => 0 < count n k i ∧ |bias n k i - profile n (portion k i)| < d
  have h₀ : (∀ j, ∃ k ≥ j, ∃ i, portion k i ∈ S ∧ ¬ F k i) → False := by
    intro h
    choose L hL I hI hf using h
    obtain ⟨x,hx,φ,hφ,hi⟩ := hc.tendsto_subseq hI
    have hL' : Tendsto L atTop atTop := tendsto_atTop_mono hL tendsto_id
    have hh : Tendsto (fun k => portion ((L ∘ φ) k) ((I ∘ φ) k)) atTop (𝓝 x) := hi
    obtain ⟨hp,ht⟩ := converges hn (hs hx) (hL'.comp hφ.tendsto_atTop) hh
    have hq := (ht.sub ((profile_cont hn (hs hx)).tendsto.comp hh)).abs
    rw [sub_self,abs_zero] at hq
    obtain ⟨k,hk,hk'⟩ := (hp.and (hq.eventually (Iio_mem_nhds hε))).exists
    exact hf (φ k) ⟨hk,hk'⟩
  apply eventually_atTop.mpr
  by_contra! h
  apply h₀
  intro j
  obtain ⟨k,hk,i,hi,hf⟩ := h j
  refine ⟨k,hk,i,hi,fun h => ?_⟩
  exact (hf h.1).not_gt h.2

theorem loss_of_bias (hb : (l:ℝ) < bias n k i) (hp : 0 < count n k i) :
    Loss n k l i := by
  rw [bias,lt_div_iff₀ (by exact_mod_cast hp : 0 < (count n k i:ℝ)),gap] at hb
  have he : ((chosenSingle n k).coeff i:ℝ) + (l:ℝ)*(count n k i:ℝ) <
      ((chosenEmpty n k).coeff i:ℝ) := by linarith
  unfold count at he
  unfold Loss
  exact_mod_cast he

theorem all_indices (hn : 0 < n) (hc : IsCompact S) (hs : S ⊆ Ioo (0:ℝ) 1)
    (he : ∀ x ∈ S, (l:ℝ)+1 ≤ profile n x) :
    ∀ᶠ k in atTop, ∀ i, portion k i ∈ S → Loss n k l i := by
  filter_upwards [uniform hn hc hs zero_lt_one] with k hk i hi
  obtain ⟨hp,h⟩ := hk i hi
  exact loss_of_bias (by linarith only [(abs_lt.mp h).1,he _ hi]) hp

end
end Theory.KitaevCut.Moving
