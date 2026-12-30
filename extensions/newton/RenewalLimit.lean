import RenewalConsequences

/-!
# Limits of approximate solutions

Uniform control of each layer at one fixed radius greater than one
suffices. A diagonal subsequence converges on every word. The same
bound permits the two infinite sums of stripped coefficients to pass
to the limit.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal
open Filter Topology Set
noncomputable section

variable {e r K : ℝ} {W : Series} {F : ℕ → Series}

/-- A common exponential envelope on the Euclidean layer norms. -/
def Within (r K : ℝ) (W : Series) : Prop :=
  ∀ n, r^n * size n W ≤ K

theorem Within.size_le (hb : Within r K W) (hr : 1 < r) (n : ℕ) :
    size n W ≤ K * (r⁻¹)^n := by
  have hr0 : 0 < r := by linarith
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr0 n), mul_comm]
  exact hb n

theorem Within.weighted (hb : Within r K W) (hr : 1 < r)
    {s : ℝ} (hs : 1 < s) (hsr : s < r) : Weighted s W := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have h : s/r < 1 := (div_lt_one hr0).mpr hsr
  have h2 : (s/r)^2 < 1 := by nlinarith [show 0 < s/r by positivity]
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) ?_
    ((summable_geometric_of_lt_one (sq_nonneg _) h2).mul_left (K^2))
  intro n
  have hu := mul_le_mul_of_nonneg_left (hb.size_le hr n) (pow_nonneg hs0.le n)
  have hu' := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hs0.le n) (size_nonneg n W)) hu 2
  refine hu'.trans_eq ?_
  rw [← pow_mul, Nat.mul_comm 2, pow_mul, ← mul_pow, div_eq_mul_inv, mul_pow s]
  ring

theorem continuous_size (n : ℕ) : Continuous (size n) := by
  unfold size mass layer
  fun_prop

theorem continuous_tail (i : Bool) : Continuous (tailAt i) := by
  exact continuous_pi fun w => continuous_apply (i :: w)

theorem continuous_toggle : Continuous toggle := by
  apply continuous_pi
  rintro (_ | ⟨i,w⟩)
  · exact continuous_const
  · exact continuous_apply ((!i) :: w)

theorem continuous_grade : Continuous grade := by
  exact continuous_pi fun w => continuous_const.mul (continuous_apply w)

theorem continuous_proj : Continuous proj := by
  have h : Continuous endOne := by
    refine continuous_pi fun w => ?_
    by_cases hw : w.getLast? = some true
    · simpa only [endOne, hw, ↓reduceIte] using
        (continuous_apply (A := fun _ : Word => ℝ) w)
    · simp only [endOne, hw, ↓reduceIte]
      exact continuous_const
  exact h.add ((continuous_apply []).smul continuous_const)

theorem continuous_charge (e : ℝ) : Continuous (charge e) := by
  apply continuous_pi
  intro w
  induction w with
  | nil => exact continuous_const
  | cons i w ih =>
    cases i
    · exact (continuous_const.mul (continuous_apply _)).add (ih.comp (continuous_tail false))
    · exact ((continuous_const.mul (continuous_apply _)).sub (ih.comp (continuous_tail true))).sub
        (continuous_const.mul ((continuous_pi_iff.mp continuous_toggle w).comp (continuous_tail true)))

theorem continuous_product : Continuous (fun p : Series × Series => p.1 ⋆ᵣ p.2) := by
  apply continuous_pi
  intro w
  induction w with
  | nil => simp only [mul]; fun_prop
  | cons i w ih =>
    simp only [mul]
    apply Continuous.add
    · exact (show Continuous (fun a : Series × Series => a.1 []) by fun_prop).mul
        (show Continuous (fun a : Series × Series => a.2 (i :: w)) by fun_prop)
    · exact ih.comp (((continuous_tail i).comp continuous_fst).prodMk continuous_snd)

theorem product_limit {B : ℕ → Series} {b : Series} (hF : Tendsto F atTop (𝓝 W))
    (hB : Tendsto B atTop (𝓝 b)) :
    Tendsto (fun j => F j ⋆ᵣ B j) atTop (𝓝 (W ⋆ᵣ b)) :=
  (continuous_product.tendsto (W,b)).comp (hF.prodMk_nhds hB)
theorem run_limit {op : ℕ → Series → Series}
    (hc : ∀ k, Continuous (op k)) (hs : ∀ k n f, size n (op k f) ≤ size (n+k) f)
    (hr : 1 < r) (hb : ∀ j, Within r K (F j))
    (hF : Tendsto F atTop (𝓝 W)) : Tendsto (fun j => run op (F j)) atTop (𝓝 (run op W)) := by
  have hr0 : 0 < r := by linarith
  have hg := summable_geometric_of_lt_one (inv_pos.mpr hr0).le (inv_lt_one_of_one_lt₀ hr)
  refine tendsto_pi_nhds.mpr fun w => ?_
  apply tendsto_tsum_of_dominated_convergence (f := fun j k => op k (F j) w)
    (g := fun k => op k W w) (hg.mul_left (K*(r⁻¹)^w.length))
  · intro k
    exact tendsto_pi_nhds.mp (((hc k).tendsto W).comp hF) w
  · exact Eventually.of_forall fun j k => by
      rw [Real.norm_eq_abs]
      refine (coeff_bound (op k (F j)) w).trans ((hs k _ _).trans ?_)
      rw [mul_assoc, ← pow_add]
      exact (hb j).size_le hr _

theorem equation_limit (e : ℝ) (hr : 1 < r)
    (hb : ∀ j, Within r K (F j)) (hF : Tendsto F atTop (𝓝 W)) :
    Tendsto (fun j => G e (F j)) atTop (𝓝 (G e W)) := by
  have hx : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  have hy : Tendsto (fun _ : ℕ => y) atTop (𝓝 y) := tendsto_const_nhds
  have h1 : Tendsto (fun j => leftRun (F j)) atTop (𝓝 (leftRun W)) :=
    run_limit (op := front) (fun k => continuous_pi fun _ => continuous_apply _)
      (fun k n f => size_front n f k) hr hb hF
  have h2 : Tendsto (fun j => rightRun e (F j)) atTop (𝓝 (rightRun e W)) :=
    (tendsto_const_nhds.smul ((continuous_proj.tendsto W).comp hF)).add
      (tendsto_const_nhds.smul (run_limit (op := back)
        (fun k => continuous_pi fun _ => continuous_apply _)
        (fun k n f => size_back n f k) hr hb hF))
  have h3 : Tendsto (fun j => plus e (F j)) atTop (𝓝 (plus e W)) :=
    (((continuous_charge e).tendsto W).comp hF).add
      (tendsto_const_nhds.smul ((continuous_toggle.tendsto W).comp hF))
  have hc : Continuous stripRight := continuous_pi fun _ => continuous_apply _
  have h4 := h3.add ((hc.tendsto _).comp h2)
  have h5 := h4.sub (tendsto_const_nhds.smul (product_limit hF hy) (c := (2:ℝ)))
  have h6 := h5.sub (tendsto_const_nhds.smul (((continuous_tail true).tendsto _).comp h1) (c := e))
  have h7 := h6.add (tendsto_const_nhds.smul (product_limit hF (product_limit hy h1)) (c := e))
  exact (h7.sub (product_limit h2 (product_limit hy hF))).sub
    (tendsto_const_nhds.smul (product_limit hF (product_limit hy (product_limit hx hF))))

theorem compact_subseq (hr : 1 < r) (hb : ∀ j, Within r K (F j)) :
    ∃ (V : Series) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (F ∘ φ) atTop (𝓝 V) ∧ Within r K V := by
  let m : Word → ℝ := fun w => K * (r⁻¹)^w.length
  have hc : IsCompact {V : Series | ∀ w, V w ∈ Icc (-(m w)) (m w)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨V,_,φ,hφ,hV⟩ := hc.tendsto_subseq (x := F) fun j w =>
    abs_le.mp ((coeff_bound (F j) w).trans ((hb j).size_le hr w.length))
  refine ⟨V, φ, hφ, hV, fun n => ?_⟩
  apply le_of_tendsto (tendsto_const_nhds.mul (((continuous_size n).tendsto V).comp hV))
  exact Eventually.of_forall fun j => hb (φ j) n

/-- Approximate solutions need only have one common exponential envelope.
The residual can tend to zero in the topology of coefficientwise convergence. -/
theorem solution_of_approx (hr : 1 < r) (hb : ∀ j, Within r K (F j))
    (hp : ∀ j, grade (F j) = F j) (h0 : ∀ j, F j [] = e/2)
    (hg : Tendsto (fun j => G e (F j)) atTop (𝓝 0)) : HasSolution e := by
  obtain ⟨V, φ, hφ, hV, hB⟩ := compact_subseq hr hb
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  refine ⟨s, V, hs, hB.weighted hr hs hsr, ?_, ?_, ?_⟩
  · have hu := (continuous_grade.tendsto V).comp hV
    exact tendsto_nhds_unique hu (by simpa only [Function.comp_def, hp] using hV)
  · exact tendsto_nhds_unique (tendsto_pi_nhds.mp hV [])
      (by simp only [Function.comp_apply, h0]; exact tendsto_const_nhds)
  · exact tendsto_nhds_unique (equation_limit e hr (fun j => hb (φ j)) hV)
      (hg.comp hφ.tendsto_atTop)

end
end Theory.KitaevCut.Renewal
