import MovingBlock

/-!
# One decay rate for all radii in a neighborhood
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

def Handles (n : ℕ) (x c R B : ℝ) :=
  ∀ k : ℕ, ∀ θ : ℝ, |θ| ≤ π → 1/2 ≤ 1-c*θ^2 ∧ 1-c*θ^2 ≤ 1 ∧
    Dom (mode n x) (R*(1-c*θ^2)^k) (paths n x θ k) ∧
    Area (mode n x) (B*(1-c*θ^2)^k) (paths n x θ k) (labelled n x θ k)

theorem handles_near (hn : 0 < n) (ht : 0 < t) :
    ∃ c R B : ℝ, 0 < c ∧ 0 < R ∧ 0 < B ∧ ∀ᶠ x in 𝓝 t, Handles n x c R B := by
  obtain ⟨l,hl⟩ := eventually_atTop.mp (plain_ready ht (mode_good ht n)).2
  obtain ⟨M,hM,hm⟩ := column_near hn ht (hl l le_rfl)
  obtain ⟨D,hD,hd⟩ := column_near hn ht (hl (l+1) (Nat.le_succ _))
  obtain ⟨δ,hδ,hq⟩ := loss_near hn ht
  obtain ⟨A,hA,ha⟩ := allowance_near hn ht
  obtain ⟨c,hc,h⟩ := choose_rate hM hδ hD l (show 0 < π^2 by positivity)
  let R := 2^(l+1)*A
  have hR : 0 < R := by unfold R; positivity
  refine ⟨c,R,reserve (l+1) R D,hc,hR,reserve_pos (Nat.succ_pos _) hR D,?_⟩
  filter_upwards [hm,hd,hq,ha,Ioi_mem_nhds ht] with x hm' hd' hq' ha' hx
  intro k θ hθ
  obtain ⟨hr,hr',h1,h2⟩ := h _ (sq_nonneg θ) (sq_le_sq.mpr (hθ.trans (le_abs_self _)))
  have hp := (plain_ready hx (mode_good hx n)).1
  have hu := mode_pos hx n
  have hb : Dom (mode n x) A (paths n x θ 0) := by
    intro i
    simpa [paths,normalized,half] using ha' i
  have hw : labelled n x θ 0 = 0 := by
    funext i; simp [labelled,normalized,pick]
  have hU := phase_control hx n θ
  have hv := paths_step n x θ
  have he := decay_v hU hp hv hb hA.le hu (hq' θ hθ)
    (mul_nonneg hδ.le (sq_nonneg θ)) hm' hr h1
  exact ⟨hr,hr',he k,decay_area hU hp (select_control hx n θ) hu hv (labelled_step n x θ)
    hw he hR hr hr' (Nat.succ_pos _) hD hd' h2 k⟩

theorem wedge_near (hn : 0 < n) (ht : 0 < t) :
    ∃ M : ℝ, ∀ᶠ x in 𝓝 t, ∀ k : ℕ, ∀ θ : ℝ, |θ| ≤ π →
      ‖wedge (track n x θ k) (tagged n x θ k)‖ ≤ M := by
  obtain ⟨c,R,B,hc,hR,hB,h⟩ := handles_near hn ht
  let W : Mat n := fun _ _ => B
  refine ⟨‖W‖,?_⟩
  filter_upwards [h,Ioi_mem_nhds ht] with x h hx k θ hθ
  obtain ⟨h₁,h₂,_,he⟩ := h k θ hθ
  rw [track,tagged,wedge_scale,norm_smul,norm_pow,norm_pow,turn_norm,one_pow,one_pow,one_mul]
  apply Saddle.norm_le
  have hf : B*(1-c*θ^2)^k ≤ B := mul_le_of_le_one_right hB.le
    (pow_le_one₀ (le_trans (by norm_num) h₁) h₂)
  intro i j
  have hh := area_mono (mode_pos hx n) he hf i j
  refine hh.trans ?_
  exact (mul_le_of_le_one_right (mul_pos hB (mode_pos hx n i)).le (moderate hx j)).trans
    (mul_le_of_le_one_right hB.le (moderate hx i))

end
end Theory.KitaevCut.Moving
