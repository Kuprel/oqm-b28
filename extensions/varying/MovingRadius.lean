import FractionGrid

/-!
# A common bound for the loss at the empty loop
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

theorem room {ι : Type} [Fintype ι] (f g : ℝ → ι → ℝ)
    (hf : ∀ i, ContinuousAt (fun r => f r i) t) (hg : ∀ i, ContinuousAt (fun r => g r i) t)
    (h : ∀ i, 0 < g t i) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ x in 𝓝 t, ∀ i, d * f x i ≤ g x i := by
  obtain ⟨A,hA,hb⟩ := PairDecay.bounded h (f t)
  have hd : 0 < A⁻¹ / 2 := by positivity
  refine ⟨_,hd,eventually_all.mpr fun i => ?_⟩
  have he : A⁻¹ * f t i ≤ g t i := (inv_mul_le_iff₀ hA).mpr (hb i)
  have hl : A⁻¹ / 2 * f t i < g t i := by linarith only [he,h i]
  have hc : ContinuousAt (fun x => g x i - A⁻¹/2 * f x i) t :=
    (hg i).sub (continuousAt_const.mul (hf i))
  filter_upwards [hc.eventually (Ioi_mem_nhds (sub_pos.mpr hl))] with x hx
  exact (sub_pos.mp hx).le

def fee (a b : ℝ) := a*b*(2/π^2)/(a+b)

theorem mix_drop (ha : 0 < a) (hb : 0 < b) (hθ : |θ| ≤ π) :
    ‖mix a b θ‖ + fee a b*θ^2 ≤ a+b := by
  unfold fee
  apply from_square (add_pos ha hb)
  rw [mix_square]
  have he : (a+b)*(a*b*(2/π^2)/(a+b)) = a*b*(2/π^2) :=
    mul_div_cancel₀ _ (add_pos ha hb).ne'
  have hq := mul_le_mul_of_nonneg_left (Real.cos_le_one_sub_mul_cos_sq hθ)
    (mul_pos ha hb).le
  linarith only [hq,congrArg (fun x => x*θ^2) he]

theorem loss_near (hn : 0 < n) (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in 𝓝 t, ∀ θ : ℝ, |θ| ≤ π →
      ‖phase n x θ (vac n) (vac n)‖ + δ*θ^2 ≤ PairDecay.plain n x (vac n) (vac n) := by
  let u := fun x => bare n x (vac n) (vac n)
  let v := fun x => PairDecay.weighted n x (vac n) (vac n)
  have pos {x : ℝ} (hx : 0 < x) : 0 < u x ∧ 0 < v x := by
    have hg := growth_pos hx n
    have hm := PinRow.marked_pos hn
    constructor
    · unfold u bare natural
      rw [Matrix.add_apply,Matrix.one_apply_eq]
      positivity
    unfold v PairDecay.weighted
    positivity
  have h₁ : ContinuousAt u t :=
    ((growth_cont hn ht).inv₀ (growth_pos ht n).ne').mul continuousAt_const
  have h₂ : ContinuousAt v t :=
    ((growth_cont hn ht).inv₀ (growth_pos ht n).ne').mul (continuousAt_id.mul continuousAt_const)
  obtain ⟨ha,hb⟩ := pos ht
  have h : ContinuousAt (fun x => fee (u x) (v x)) t :=
    ((h₁.mul h₂).mul continuousAt_const).div (h₁.add h₂) (add_pos ha hb).ne'
  have hp : 0 < fee (u t) (v t) := by unfold fee; positivity
  refine ⟨_,half_pos hp,?_⟩
  filter_upwards [h.eventually (Ioi_mem_nhds (half_lt_self hp)),Ioi_mem_nhds ht]
    with x hx hx' θ hθ
  rw [split_plain]
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (le_of_lt hx) (sq_nonneg θ)) _).trans
    (mix_drop (pos hx').1 (pos hx').2 hθ)

end
end Theory.KitaevCut.Moving
