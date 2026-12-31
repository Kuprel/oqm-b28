import AccumScale

/-!
# A one-dimensional sequence of integer comparisons with a strict margin
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Accum
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Vec n}

theorem total_limit (ht : 0 < t) (hu : Good (D t n) u 0) (d : ℕ) :
    Tendsto (fun k : ℕ => ((scale n t)⁻¹ ^ k)^2 * total n k d t) atTop
      (𝓝 ((((d:ℝ)+1) * (u ⬝ᵥ (direction n *ᵥ u)) - 1) * record (project u)^2)) := by
  have h := ((record_cont n).tendsto _).comp (all_limit ht hu)
  have h1 := ((change_limit ht hu).const_mul ((d:ℝ)+1)).add ((h.pow 2).const_mul (d:ℝ))
  simp only [Function.comp_def] at h1
  simp only [total_scaled]
  convert h1 using 2
  ring

theorem eventual_loss (ht : 0 < t) (hu : Good (D t n) u 0)
    (hs : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) (d : ℕ) :
    ∀ᶠ k in atTop, total n k d t < 0 := by
  have hp := project_value ht hu
  have h1 : ((d:ℝ)+1) * (u ⬝ᵥ (direction n *ᵥ u)) - 1 < 0 :=
    sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hs).trans_lt zero_lt_one)
  have h2 := mul_neg_of_neg_of_pos h1 (sq_pos_of_pos hp)
  filter_upwards [(total_limit ht hu d).eventually (gt_mem_nhds h2)] with k hk
  exact neg_of_mul_neg_right hk (sq_nonneg _)

theorem necessary (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∀ᶠ n in atTop, ∀ d, ∀ᶠ k in atTop, ∃ i ≤ 2*k, Fail n k d i := by
  obtain ⟨N,z,hz⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr h)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨u,hu,hs⟩ := (hz.falls j).nonpositive
  intro d
  exact (eventual_loss (hz.falls j).pos hu hs d).mono fun _ h1 =>
    fail_of_total (hz.falls j).pos h1

theorem single (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (test : ∃ᶠ n in atTop, ∃ d, ∃ᶠ k in atTop, ∀ i ≤ 2*k, ¬ Fail n k d i) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra he
  obtain ⟨n,⟨d,hh⟩,hn⟩ := (test.and_eventually (necessary hp he)).exists
  obtain ⟨k,hk,i,hi,hf⟩ := (hh.and_eventually (hn d)).exists
  exact hk i hi hf

end
end Theory.KitaevCut.Accum
