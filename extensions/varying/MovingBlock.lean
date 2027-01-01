import MovingRadius

/-!
# Bounds for the positive mode and ordinary powers at nearby radii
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

theorem moderate (ht : 0 < t) (i : Cube n) : mode n t i ≤ 1 := by
  have hh : mode n t i * mode n t i ≤ mode n t ⬝ᵥ mode n t :=
    Finset.single_le_sum (f:=fun j => mode n t j * mode n t j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ _)
  rw [(mode_good ht n).unit] at hh
  nlinarith

theorem allowance_near (hn : 0 < n) (ht : 0 < t) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x in 𝓝 t, ∀ i, 1 ≤ A * mode n x i := by
  obtain ⟨d,hd,hh⟩ := room (fun _ _ => 1) (mode n) (fun _ => continuousAt_const)
    (tendsto_pi_nhds.mp (mode_cont hn ht)) (mode_pos ht n)
  refine ⟨d⁻¹,inv_pos.mpr hd,?_⟩
  filter_upwards [hh] with x hx i
  exact (le_inv_mul_iff₀ hd).mpr (hx i)

theorem column_near (hn : 0 < n) (ht : 0 < t)
    (hl : ∀ i, 0 < (PairDecay.plain n t ^ l) i (vac n)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x in 𝓝 t, ∀ i,
      M * mode n x i ≤ (PairDecay.plain n x ^ l) i (vac n) * mode n x (vac n) := by
  have hp : ContinuousAt (fun x => PairDecay.plain n x ^ l) t := (plain_cont hn ht).pow l
  have hu := tendsto_pi_nhds.mp (mode_cont hn ht)
  exact room (mode n)
    (fun x i => (PairDecay.plain n x ^ l) i (vac n) * mode n x (vac n))
    hu (fun i => (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hp i) (vac n)).mul (hu _))
    (fun i => mul_pos (hl i) (mode_pos ht n _))

theorem powers_near (hn : 0 < n) (ht : 0 < t) :
    ∃ M : ℝ, ∀ᶠ x in 𝓝 t, ∀ θ : ℝ, ∀ j : ℕ, ‖(phase n x θ)^j‖ ≤ M := by
  obtain ⟨A,hA,h⟩ := allowance_near hn ht
  let W : Mat n := fun _ _ => A
  refine ⟨‖W‖,?_⟩
  filter_upwards [h,Ioi_mem_nhds ht] with x hx hx' θ j
  have hp := (plain_ready hx' (mode_good hx' n)).1
  have hc := control_pow (phase_control hx' n θ) j
  apply Saddle.norm_le
  intro i b
  have hh : Dom (mode n x) A (Pi.single b (1:ℂ)) := by
    intro a
    apply le_trans _ (hx a)
    by_cases hab : a = b <;> simp [hab]
  have hv := PairDecay.stable hc (fix_pow hp j) hh i
  rw [mulVec_single_one] at hv
  exact hv.trans (mul_le_of_le_one_right hA.le (moderate hx' _))

end
end Theory.KitaevCut.Moving
