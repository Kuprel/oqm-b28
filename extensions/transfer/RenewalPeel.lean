import RenewalRemove

/-!
# Summing all matched lengths

For a fixed coefficient column f, sum all removed prefixes or suffixes.
The condition on the column uses the reciprocal radius since the
matched symbols are being consumed from the input.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Transfer
open Filter Topology Finset Galerkin
noncomputable section

def peel (d : Bool) (f u : Series) : Series := fun w => ∑' k, remove d k f u w

variable {p r c : ℝ} {f u v : Series}

theorem remove_cost (hp : 1 < p) (d : Bool) (hu : Within p c u) (f : Series) (k n : ℕ) :
    p^n * size n (remove d k f u) ≤ levelNorm p⁻¹ f k * c := by
  have h0 : 0 < p := by linarith
  apply le_trans (mul_le_mul_of_nonneg_left (remove_size d k f u n) (pow_nonneg h0.le _))
  apply le_trans _ (mul_le_mul_of_nonneg_left (hu (n+k)) (level_nonneg (by positivity) f k))
  unfold levelNorm
  rw [pow_add,inv_pow]
  exact le_of_eq (by field_simp)

theorem remove_series (hp : 1 < p) (d : Bool) (hu : Enveloped p u)
    (hf : Known p⁻¹ f) (w : Word) : Summable (fun k => remove d k f u w) := by
  obtain ⟨c,_,hc⟩ := hu
  have hf' : Summable (levelNorm p⁻¹ f) := hf
  apply Summable.of_norm_bounded (hf'.mul_right c)
  intro k
  rw [Real.norm_eq_abs]
  apply le_trans _ (remove_cost hp d hc f k w.length)
  exact (coeff_bound _ _).trans
    (le_mul_of_one_le_left (size_nonneg _ _) (one_le_pow₀ hp.le))

theorem peel_bound (hp : 1 < p) (d : Bool) (hf : Known p⁻¹ f) : Control p (peel d f) := by
  have hp0 : 0 < p := by linarith
  have hn := level_nonneg (inv_nonneg.mpr hp0.le) f
  have hs : Summable (levelNorm p⁻¹ f) := hf
  refine ⟨∑' k, levelNorm p⁻¹ f k,tsum_nonneg hn,?_⟩
  intro u c hc hu n
  have lim : Tendsto (fun j => ∑ k ∈ range j, remove d k f u) atTop (𝓝 (peel d f u)) := by
    rw [tendsto_pi_nhds]
    intro w
    simp only [Finset.sum_apply,peel]
    exact (remove_series hp d ⟨c,hc,hu⟩ hf w).hasSum.tendsto_sum_nat
  apply le_of_tendsto (((continuous_size n).continuousAt.tendsto.comp lim).const_mul (p^n))
  apply Eventually.of_forall
  intro j
  have hh := hs.sum_le_tsum (range j) (fun i _ => hn i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh hc)
  simp only [Function.comp_apply]
  apply le_trans (mul_le_mul_of_nonneg_left (size_sum ..) (pow_nonneg hp0.le _))
  rw [Finset.mul_sum,Finset.sum_mul]
  exact sum_le_sum fun k _ => remove_cost hp d hu f k n

theorem peel_acts (hp : 1 < p) (d : Bool) (hf : Known p⁻¹ f) : Acts p (peel d f) := by
  refine ⟨peel_bound hp d hf,?_⟩
  intro u v a hu hv
  funext w
  have hx := remove_series hp d hu hf w
  have hy := remove_series hp d hv hf w
  simp only [peel,remove_linear,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [hx.tsum_sub (hy.mul_left a),tsum_mul_left]

theorem regular_peel (hr : 1 < r) (d : Bool) (hf : Margin r⁻¹ f) :
    Regular r (peel d f) := by
  obtain ⟨s,hs,hw⟩ := hf
  obtain ⟨c,hc⟩ := hw.bounded
  have h0 : 0 < r := by linarith
  have hh : ∀ᶠ p : ℝ in 𝓝 r, p⁻¹ < s :=
    (continuousAt_inv₀ h0.ne').tendsto.eventually (gt_mem_nhds hs)
  filter_upwards [hh,lt_mem_nhds hr] with p hp h1
  exact peel_acts h1 d (known_of_envelope (inv_pos.mpr (by linarith)) hp hc.within)

end
end Theory.KitaevCut.Renewal.Transfer
