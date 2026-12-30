import SpliceRate

/-!
# A real observable with a square-root scaling law

The formula uses just the vacuum and the singly occupied configurations.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Splice
open Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}
open Filter

/-- One plus the ratio of the summed single occupations to the vacuum. -/
def signal (e : ℝ) (n : ℕ) : ℝ :=
  if he : 0 < e then
    let u := (exists_arm he n).choose
    1 + singles n u / u (vac n)
  else 1

theorem signed_signal (he : 0 < e) {u : Cube n → ℝ} (hu : Good (arm e n) u s) :
    s = e * signal e n := by
  rw [signal,dite_eq_left he]
  have hv := (exists_arm he n).choose_spec.choose_spec
  exact (arm_unique he hu hv).trans (ratio he hv)

theorem signal_eq (he : 0 < e) {u : Cube n → ℝ} (hu : Good (arm e n) u s) :
    signal e n = 1 + singles n u / u (vac n) :=
  mul_left_cancel₀ he.ne' ((signed_signal he hu).symm.trans (ratio he hu))

theorem signal_ge (he : 0 < e) (n : ℕ) : 1 ≤ signal e n := by
  obtain ⟨u,s,hu⟩ := exists_arm he n
  apply (mul_le_mul_iff_right₀ he).mp
  rw [mul_one,← signed_signal he hu]
  exact signed_lower he hu

theorem signal_strict (he : 0 < e) : StrictMono (signal e) := by
  intro i j hj
  obtain ⟨u,s,hu⟩ := exists_arm he i
  obtain ⟨v,t,hv⟩ := exists_arm he j
  apply (mul_lt_mul_iff_right₀ he).mp
  rw [← signed_signal he hu,← signed_signal he hv]
  exact growing he hu hv hj

theorem signal_test (he : 0 < e) :
    bulk e = 0 ↔ ∀ n : ℕ, √2 * e * signal e n < 1 := by
  rw [zero_iff_ratio he]
  constructor
  · intro h n
    obtain ⟨u,s,hu⟩ := exists_arm he n
    rw [signal_eq he hu]
    exact h n u s hu
  · intro h n u s hu
    rw [← signal_eq he hu]
    exact h n

theorem bounded_signal (he : 0 < e) :
    bulk e = 0 ↔ ∃ K : ℝ, ∀ N : ℕ, ∃ n ≥ N, signal e n ≤ K := by
  rw [zero_iff_bounded_ratios he]
  constructor
  · rintro ⟨K,h⟩
    refine ⟨1+K,fun N => ?_⟩
    obtain ⟨n,hn,u,s,hu,hk⟩ := h N
    exact ⟨n,hn,by rw [signal_eq he hu];linarith⟩
  · rintro ⟨K,h⟩
    refine ⟨K,fun N => ?_⟩
    obtain ⟨n,hn,hk⟩ := h N
    obtain ⟨u,s,hu⟩ := exists_arm he n
    rw [signal_eq he hu] at hk
    exact ⟨n,hn,u,s,hu,by linarith⟩

theorem signal_error (he : 0 < e) (n : ℕ) :
    |√(2*bulk e) * √((n:ℝ)+1) - e/(2+e)*signal e n| ≤ 2 := by
  have ha : 1/(2+e) ∈ Icc (0:ℝ) (1/2) :=
    ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 2+e)).mpr (by linarith)⟩
  have hr : 1-1/(2+e) = (1/(2+e))*(1+e) := by field_simp;ring
  obtain ⟨u,s,hu⟩ := exists_arm he n
  rw [show e/(2+e)*signal e n = 1/(2+e)*s by rw [signed_signal he hu];ring]
  exact finite_error he ha hr hu

theorem signal_limit (he : 0 < e) :
    Tendsto (fun n : ℕ => signal e n / √((n:ℝ)+1)) atTop
      (𝓝 (√(2*bulk e) / (e/(2+e)))) := by
  let a := e/(2+e)
  have ha : 0 < a := by unfold a; positivity
  have ht : Tendsto (fun n : ℕ => √((n:ℝ)+1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun n : ℕ =>
      show (n:ℝ) ≤ n+1 by linarith) tendsto_natCast_atTop_atTop)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ht.const_div_atTop (2/a)) (fun _ => dist_nonneg) ?_
  intro n
  let b := √((n:ℝ)+1)
  have hb : 0 < b := by unfold b; positivity
  change dist (signal e n / b) (√(2*bulk e)/a) ≤ 2/a/b
  rw [Real.dist_eq,abs_sub_comm,
    show √(2*bulk e)/a - signal e n / b = (√(2*bulk e)*b - a*signal e n)/a/b
      by field_simp,abs_div,abs_div,abs_of_pos ha,abs_of_pos hb]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (signal_error he n) ha.le) hb.le

end
end Theory.KitaevCut.Splice
