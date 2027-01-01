import OddsLimit

/-!
# Two-sided estimates simultaneous in the mark fraction
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Odds
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band Moving
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

variable {S : Set ℝ}

theorem uniform (hn : 0 < n) (hc : IsCompact S) (hs : S ⊆ Ioo (0:ℝ) 1)
    (hε : 0 < d) :
    ∀ᶠ k in atTop, ∀ i, share k i ∈ S →
      0 < nextHome n k i ∧ |quotient n k i - (1 + chosen n (share k i))| < d := by
  let F := fun k i => 0 < nextHome n k i ∧ |quotient n k i - (1 + chosen n (share k i))| < d
  have h₀ : (∀ j, ∃ k ≥ j, ∃ i, share k i ∈ S ∧ ¬ F k i) → False := by
    intro h
    choose L hL I hI hf using h
    obtain ⟨x,hx,φ,hφ,hi⟩ := hc.tendsto_subseq hI
    have hL' : Tendsto L atTop atTop := tendsto_atTop_mono hL tendsto_id
    have hh : Tendsto (fun k => share ((L ∘ φ) k) ((I ∘ φ) k)) atTop (𝓝 x) := hi
    obtain ⟨hp,ht⟩ := converges hn (hs hx) (hL'.comp hφ.tendsto_atTop) hh
    have hq := (ht.sub ((chosen_cont hn (hs hx)).tendsto.comp hh)).abs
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

theorem simultaneous :
    ∀ᶠ n in atTop, ∀ᶠ k in atTop, ∀ i, share k i ∈ target →
    0 < nextHome n k i ∧
    scale n (share k i) - 5 < quotient n k i ∧
    quotient n k i < 4*scale n (share k i) + 13 ∧
    (bulk (reference (share k i)) = 0 → quotient n k i < 1+3/Turn.weight n) := by
  filter_upwards [range_all,eventually_gt_atTop 0] with n hr hn
  have hw := weight_pos n
  have hz : 0 < 1/Turn.weight n := by positivity
  have hu : 1/Turn.weight n ≤ 1 := by
    rw [div_le_iff₀ hw,one_mul]
    exact one_weight n
  filter_upwards [uniform hn (S:=target) isCompact_Icc (fun _ hx => interior hx) hz]
    with k hk i hi
  obtain ⟨h1,h2⟩ := hk i hi
  obtain ⟨hl,hh⟩ := abs_lt.mp h2
  have ht := (hr _ hi).2.le
  obtain ⟨h3,h4⟩ := bound hn hi ht
  refine ⟨h1,by linarith only [hl,h3,hu],by linarith only [hh,h4,hu],fun h => ?_⟩
  rw [show 3/Turn.weight n = 3*(1/Turn.weight n) by ring]
  linarith only [hh,small hn hi ht h,hz]

theorem signal :
    ∀ᶠ n in atTop, ∀ x ∈ target, scale n x - 5 ≤ chosen n x ∧
    chosen n x ≤ 4*scale n x + 11 ∧
    (bulk (reference x) = 0 → chosen n x ≤ 4/3 * (1/Turn.weight n)) := by
  filter_upwards [range_all,eventually_gt_atTop 0] with n hr hn x hx
  have ht := (hr _ hx).2.le
  have h := bound hn hx ht
  exact ⟨h.1,h.2,small hn hx ht⟩

end
end Theory.KitaevCut.Odds
