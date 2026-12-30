import SpliceBound

/-!
# A threshold test in a single boundary sector

At any positive density the signed values cross the threshold once as
the length grows. At zero density they all stay strictly below it.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Splice
open Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}

theorem arm_value {u : Cube n → ℝ} (hu : Good (arm e n) u s) :
    q (arm e n) u = s^2 := by
  rw [q,hu.eig,smul_dotProduct,dotProduct_smul,hu.unit,smul_eq_mul,
    smul_eq_mul,mul_one,pow_two]

theorem zero_iff (he : 0 < e) :
    bulk e = 0 ↔ ∀ n, ∃ u : Cube n → ℝ, u ⬝ᵥ u = 1 ∧ q (arm e n) u < 1/2 := by
  constructor
  · intro h n
    obtain ⟨u,s,hu⟩ := exists_arm he n
    exact ⟨u,hu.unit,(arm_value hu).trans_lt (strict he h hu)⟩
  · intro h
    refine bounded_forces_zero he (1/2) fun n => ?_
    obtain ⟨u,hu,hq⟩ := h n
    exact ⟨n,le_rfl,u,hu,hq.le⟩

theorem positive_iff (he : 0 < e) :
    0 < bulk e ↔ ∃ n, ∀ u : Cube n → ℝ, u ⬝ᵥ u = 1 → 1/2 ≤ q (arm e n) u := by
  have ha : 1/(2+e) ∈ Icc (0:ℝ) (1/2) :=
    ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 2+e)).mpr (by linarith)⟩
  have hn : 0 ≤ bulk e := density_nonneg ha
  rw [lt_iff_le_and_ne,and_iff_right hn,ne_comm,ne_eq,zero_iff he]
  push Not
  rfl

theorem zero_iff_ratio (he : 0 < e) :
    bulk e = 0 ↔ ∀ n, ∀ u : Cube n → ℝ, ∀ s, Good (arm e n) u s →
      √2 * e * (1 + singles n u / u (vac n)) < 1 := by
  refine ⟨fun hz _ _ _ h => singleton_bound he hz h,fun h => (zero_iff he).mpr ?_⟩
  intro n
  obtain ⟨u,s,hu⟩ := exists_arm he n
  have h1 := h n u s hu
  rw [mul_assoc,← ratio he hu] at h1
  have hp := he.trans_le (signed_lower he hu)
  have h2 : (√2*s)^2 < 1^2 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h2
  exact ⟨u,hu.unit,by rw [arm_value hu];linarith⟩

theorem growing (he : 0 < e) {u : Cube m → ℝ} {v : Cube n → ℝ}
    (hu : Good (arm e m) u s) (hv : Good (arm e n) v t) (hlt : m < n) : s < t := by
  choose w f hw using exists_arm he
  have mono : StrictMono f := strictMono_nat_of_lt_succ fun i => grow he (hw i) (hw (i+1))
  rw [arm_unique he hu (hw m),arm_unique he hv (hw n)]
  exact mono hlt

theorem zero_iff_bounded_ratios (he : 0 < e) :
    bulk e = 0 ↔ ∃ K : ℝ, ∀ N : ℕ, ∃ n ≥ N, ∃ u : Cube n → ℝ, ∃ s,
      Good (arm e n) u s ∧ singles n u / u (vac n) ≤ K := by
  constructor
  · intro hz
    refine ⟨1/e, fun n => ?_⟩
    obtain ⟨u,s,hu⟩ := exists_arm he n
    have ha := strict he hz hu
    refine ⟨n,le_rfl,u,s,hu,(le_div_iff₀ he).mpr ?_⟩
    nlinarith [ratio he hu]
  · rintro ⟨K,h⟩
    refine bounded_forces_zero he ((e*(1+K))^2) fun N => ?_
    obtain ⟨n,hn,u,s,hu,hq⟩ := h N
    have hs : s ≤ e*(1+K) := by
      rw [ratio he hu]
      exact mul_le_mul_of_nonneg_left (by linarith) he.le
    exact ⟨n,hn,u,hu.unit,(arm_value hu).trans_le
      (pow_le_pow_left₀ (he.trans_le (signed_lower he hu)).le hs 2)⟩

theorem positive_growth (he : 0 < e) (hp : 0 < bulk e) (K : ℝ) :
    ∃ N, ∀ n ≥ N, ∀ u : Cube n → ℝ, ∀ s, Good (arm e n) u s →
      K < singles n u / u (vac n) := by
  have h := mt (zero_iff_bounded_ratios he).mpr hp.ne'
  push Not at h
  exact h K

end
end Theory.KitaevCut.Splice
