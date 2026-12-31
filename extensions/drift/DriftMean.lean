import DriftReturn

/-!
# Limit of the excess expected number of forward marks
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Drift
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Vec n}

def excess (n k : ℕ) (t : ℝ) :=
  (put t (chosenEmpty n k) - put t (chosenSingle n k)) / put t (bothStarts n k)

theorem odds_positive (hn : 0 < n) (ht : 0 < t) (hu : Good (D t n) u s) :
    0 < odds u := by
  have hp := hu.pos (site ht n).neg (site ht n).conn
  apply div_pos _ (hp _)
  cases n with
  | zero => omega
  | succ n =>
    rw [single_step]
    exact add_pos_of_nonneg_of_pos
      (singles_nonnegative (fun i => (hp (Sum.inl i)).le)) (hp (Sum.inr _))

theorem excess_limit (hn : 0 < n) (ht : 0 < t) (hu : Good (D t n) u s) :
    Tendsto (fun k => excess n k t) atTop
      (𝓝 ((1 - u ⬝ᵥ (direction n *ᵥ u)) / (2 * odds u))) := by
  have he := odds_positive hn ht hu
  have hr := start_pos ht hu
  have h := (odds_limit ht hu).neg.div ((read_pairs ht hu).const_mul 2)
    (show 2 * (odds u * record (project u)^2) ≠ 0 by positivity)
  have eq : -((u ⬝ᵥ (direction n *ᵥ u) - 1) * record (project u)^2) /
      (2 * (odds u * record (project u)^2)) =
      (1 - u ⬝ᵥ (direction n *ᵥ u)) / (2 * odds u) := by
    field_simp
    ring
  rw [eq] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  simp only [Pi.div_apply,both,pair_identity,excess]
  have ha := lead_pos ht hu
  rw [← mul_neg,neg_sub,← mul_assoc 2, mul_comm 2 (((lead n t s)⁻¹ ^ k)^2)]
  exact mul_div_mul_left _ _ (by positivity)

theorem eventually_positive (hn : 0 < n) (ht : 0 < t) (hu : Good (D t n) u s) :
    ∀ᶠ k in atTop, 0 < put t (bothStarts n k) := by
  have hp := mul_pos (odds_positive hn ht hu) (sq_pos_of_pos (start_pos ht hu))
  filter_upwards [(read_pairs ht hu).eventually (lt_mem_nhds hp)] with k hk
  rw [pair_identity] at hk
  exact pos_of_mul_pos_right hk (sq_nonneg _)

theorem large_excess (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ x : ℝ, rootLimit < x ∧ ∀ d : ℝ, 0 ≤ d →
      ∃ b c : ℝ, x < b ∧ b < c ∧ c < lastLimit ∧
        ∀ᶠ n in atTop, ∀ t ∈ Icc b c, ∀ᶠ k in atTop, d < excess n k t := by
  obtain ⟨x,hx,h⟩ := necessary hp fail
  refine ⟨x,hx,fun d hd => ?_⟩
  obtain ⟨b,c,hb,hbc,hc,h1⟩ := h d hd
  refine ⟨b,c,hb,hbc,hc,?_⟩
  filter_upwards [h1,eventually_gt_atTop 0] with n h2 hn
  intro t ht
  have htn := ((rootLimit_mem.1.trans_lt hx).trans hb).trans_le ht.1
  have hsite := site htn n
  obtain ⟨u,s,hu⟩ := exists_good hsite.dsym hsite.neg hsite.conn
  filter_upwards [h2.2.2 t ht,eventually_positive hn htn hu] with k hk hk'
  rw [excess,lt_div_iff₀ hk']
  unfold signal at hk
  linarith only [hk]

end
end Theory.KitaevCut.Drift
