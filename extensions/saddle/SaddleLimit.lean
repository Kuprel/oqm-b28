import SaddleFactor

/-!
# A centered local limit for a matrix with a varying base point
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Saddle
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {x y w d g M : ℝ} {l : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {L : ℕ → ℕ} {P A X Y Z : ℕ → Matrix ι ι ℂ} {S U V F Q : Matrix ι ι ℂ}
  {f a₀ b₀ : ℕ → ℂ} {x₀ p₀ q₀ : ℂ}

theorem norm_error {W R : ℕ → Matrix ι ι ℂ} (hf : Tendsto (fun k => (f k)⁻¹) atTop (𝓝 1))
    (hf' : ∀ k, f k ≠ 0)
    (he : Tendsto (fun k => (L k:ℂ) • (W k * R k - f k • R k)) atTop (𝓝 0))
    (l : ℕ) : Tendsto (fun k => ((L k-l:ℕ):ℝ) *
      ‖((f k)⁻¹ • W k) * R k - R k‖) atTop (𝓝 0) := by
  have h : Tendsto (fun k => (L k:ℝ) * ‖((f k)⁻¹ • W k) * R k - R k‖)
      atTop (𝓝 0) := by
    have hh := (hf.smul he).norm
    rw [smul_zero,norm_zero] at hh
    exact hh.congr' (Eventually.of_forall fun k => by
      rw [smul_comm,smul_sub,inv_smul_smul₀ (hf' k),← Matrix.smul_mul,
        norm_smul,Complex.norm_natCast])
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => by positivity)
    (fun k => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (norm_nonneg _))

theorem limit (hl : Tendsto L atTop atTop) (l : ℕ)
    (ha : Tendsto a₀ atTop (𝓝 p₀)) (hb : Tendsto b₀ atTop (𝓝 q₀))
    (hx : ∀ k, (a₀ k*x₀).re = 0)
    (hP : Tendsto P atTop (𝓝 Q)) (hA : Tendsto A atTop (𝓝 F))
    (h1 : Tendsto X atTop (𝓝 S)) (h2 : Tendsto Y atTop (𝓝 U))
    (h3 : Tendsto Z atTop (𝓝 V))
    (hh : ∀ᶠ k in atTop, Jet (P k) (A k) (X k) (Y k) (Z k) (a₀ k) (b₀ k))
    (hp : Tendsto (fun m : ℕ => Q^m) atTop (𝓝 S))
    (hB : ∀ᶠ k in atTop, ∀ j : ℕ, ‖(P k + jump x₀ (L k) • A k)^j‖ ≤ M) :
    Tendsto (fun k => (center x₀ (a₀ k) (L k) • (P k + jump x₀ (L k) • A k))^(L k-l))
      atTop (𝓝 (Complex.exp (drift x₀ p₀ q₀) • S)) := by
  let d := drift x₀ p₀ q₀
  let v := fun k => factor x₀ (a₀ k) d (L k)
  let W := fun k => P k + jump x₀ (L k) • A k
  have hf : Tendsto (fun k => (v k)⁻¹) atTop (𝓝 1) := inv_factor_limit hl ha x₀ d
  have hw : Tendsto (fun k => (v k)⁻¹ • W k) atTop (𝓝 Q) := by
    simpa [W] using hf.smul (hP.add ((jump_limit hl x₀).smul hA))
  have he := small_error hl x₀ ha hb hA h1 h2 h3 hh
  have ht : Tendsto (fun k => ((v k)⁻¹ • W k)^(L k-l)) atTop (𝓝 S) := by
    have hk : Tendsto (fun k => L k - l) atTop atTop := by
      refine tendsto_atTop.2 fun n => ?_
      filter_upwards [hl.eventually (eventually_ge_atTop (n+l))] with k hk
      exact Nat.le_sub_of_add_le hk
    refine stable (M:=Real.exp |d.re| * M) hk hw (quad_limit hl x₀ h1 h2 h3) hp ?_
      (norm_error hf (fun _ => Complex.exp_ne_zero _) he l)
    filter_upwards [hl.eventually (eventually_gt_atTop 0),hB] with k hk hm
    intro j hj
    rw [smul_pow,norm_smul]
    exact mul_le_mul (inverse_bound (hx k) d hk (hj.trans (Nat.sub_le _ _)))
      (hm j) (norm_nonneg _) (Real.exp_pos _).le
  refine ((recenter_limit hl d l).smul ht).congr' ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0),hl.eventually (eventually_ge_atTop l)]
    with k hk hk'
  rw [smul_pow,smul_pow,smul_smul,center_power hk hk' _ _ d]

end
end Theory.KitaevCut.Saddle
