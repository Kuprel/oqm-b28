import FallTest

/-!
# A test using just the signed eigenvector and the parameter direction
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Descent
open Splice _root_.Theory.KitaevCut.Localization Filter Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}
variable {a b x y z k p : ℝ}

theorem level_bound (ht : 0 < t) (n : ℕ) : level t n ≤ t^2 := by
  have ha : arm 0 n = arm t n + (0-t) • direction n := by
    rw [arm,arm,affine 0 t]
    abel
  obtain ⟨_,hsite⟩ := has_site ht n
  have hs : (arm 0 n)ᵀ = arm 0 n := by
    rw [ha,transpose_add,hsite.dsym,transpose_smul,direction_symm]
  let u : Cube n → ℝ := Pi.single (vac n) 1
  have hu : u ⬝ᵥ u = 1 := by simp [u]
  have hv : arm 0 n *ᵥ u = 0 := by
    funext i
    rw [← dotProduct_single_one (arm 0 n *ᵥ u) i,← symm_dot hs]
    unfold u
    rw [single_one_dotProduct,vacuum]
    simp
  have hh := trial_change ht hu 0
  simpa [cost,q,response,hv] using hh

theorem signed_bound (ht : 0 < t) (ht' : t ≤ 1)
    {u : Cube n → ℝ} (hu : Good (arm t n) u s) :
    s ≤ √((n:ℝ)+1) := by
  have h := level_bound ht n
  rw [level,← signed_signal ht hu,div_le_iff₀ (by positivity)] at h
  have hh := mul_le_mul_of_nonneg_right (show t^2 ≤ 1 by nlinarith)
    (show 0 ≤ (n:ℝ)+1 by positivity)
  exact Real.le_sqrt_of_sq_le (by linarith only [h,hh])

theorem negative_direction (ht : 0 < t) (ht' : t ≤ 1) (hk : 0 < k)
    {u : Cube n → ℝ} (hu : Good (arm t n) u s) (h : response t u ≤ -2*k) :
    u ⬝ᵥ (direction n *ᵥ u) ≤ -k*√((n:ℝ)+1) := by
  have hs := ht.trans_le (signed_lower ht hu)
  have hh := mul_le_mul_of_nonneg_right (signed_bound ht ht' hu)
    (show 0 ≤ k*√((n:ℝ)+1) by positivity)
  rw [mul_left_comm (√((n:ℝ)+1)) k,← pow_two,Real.sq_sqrt (by positivity)] at hh
  rw [response_of_good hu,div_le_iff₀ (by positivity)] at h
  apply le_of_mul_le_mul_left _ hs
  linarith only [hh,h]

theorem direction_window
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ b c k : ℝ, rootLimit < b ∧ b < c ∧ c < lastLimit ∧ 0 < k ∧
      ∀ᶠ n in atTop, firstRoot n < b ∧ c < lastRoot n ∧
        ∀ z ∈ Icc b c, ∀ (u : Cube n → ℝ) (s : ℝ), Good (arm z n) u s →
          u ⬝ᵥ (direction n *ᵥ u) ≤ -k*√((n:ℝ)+1) := by
  obtain ⟨b,c,k,r,hb,hbc,hc,hk,hr,he⟩ := negative_window hp h
  have h₁ : lastLimit < 1 :=
    (lastLimit_lt 0).trans_le (root_bounds (lastRoot_greatest 0).1.1 (lastRoot_greatest 0).1.2).2
  refine ⟨b,c,k,hb,hbc,hc,hk,?_⟩
  filter_upwards [he] with j hj
  refine ⟨hj.1,hj.2.1,fun z hz u s hu => ?_⟩
  have ht := (rootLimit_mem.1.trans_lt hb).trans_le hz.1
  apply negative_direction ht (hz.2.trans (hc.trans h₁).le) hk hu
  exact hj.2.2 z hz u hu.unit (by rw [realized ht hu]; linarith)

theorem single_of_direction
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ∀ t : ℚ, 0 < (t:ℝ) → ∃ K : ℝ, ∀ N : ℕ, ∃ n ≥ N,
      firstRoot n < t → (t:ℝ) < lastRoot n →
        ∃ (u : Cube n → ℝ) (s : ℝ), Good (arm t n) u s ∧
          -K ≤ u ⬝ᵥ (direction n *ᵥ u)) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra fail
  obtain ⟨b,c,k,hb,hbc,_,hk,he⟩ := direction_window hp fail
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn hbc
  obtain ⟨K,hK⟩ := h t ((rootLimit_mem.1.trans_lt hb).trans ht)
  have hh : Tendsto (fun n : ℕ => √((n:ℝ)+1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun n : ℕ =>
      show (n:ℝ) ≤ n+1 by linarith) tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.and (hh.eventually (eventually_gt_atTop (K/k))))
  obtain ⟨n,hn,hgood⟩ := hK N
  obtain ⟨⟨hf,hl,hneg⟩,hlg⟩ := hN n hn
  obtain ⟨u,s,hu,hs⟩ := hgood (hf.trans ht) (ht'.trans hl)
  have hd := hneg t ⟨ht.le,ht'.le⟩ u s hu
  have hh' := (div_lt_iff₀ hk).mp hlg
  linarith only [hs,hd,hh']

end
end Theory.KitaevCut.Descent
