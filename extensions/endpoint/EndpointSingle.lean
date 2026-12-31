import EndpointDensity

/-!
# One even length suffices for the zero set

The second step is needed only for the sharper monotonicity conclusion.
A single endpoint fraction already controls the total energy within
absolute constants.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.Endpoint
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem gain_le_one (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) : gain α n k ≤ 1 := by
  have hs := (parameter_pos ha).le
  have hf := factor_pos hs n
  have hp := paths_pos hs n k
  have hd := back_nonneg hs n k
  rw [gain_eq ha]
  exact sub_le_self _ (by positivity)

theorem ratio2_le_gain (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    ratio2 α n k ≤ gain α n (2*k) := by
  rw [two_steps ha]
  exact mul_le_of_le_one_right (gain_pos ha n _).le (gain_le_one ha n _)

theorem gain_upper (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    gain α n (2*k) ≤ root α n := by
  have hf := factor_pos (parameter_pos ha).le n
  have hp := paths_pos (parameter_pos ha).le n (2*k)
  obtain ⟨u,hu,he⟩ := eigen ha n
  have h := rayleigh hu (kernel_nonneg (parameter_pos ha).le n) (kernel_symm _ _) he
    ((kernel (parameter α) n)^k *ᵥ fun _ => 1)
  have e : paths (parameter α) n (2*k+1) ≤
      factor (parameter α) n * root α n * paths (parameter α) n (2*k) := by
    rw [paths,paths,show 2*k+1 = k+(1+k) by omega,pairing (kernel_symm _ _),
      pow_add,pow_one,← mulVec_mulVec,two_mul,pairing (kernel_symm _ _)]
    exact h
  rw [gain,mass,mass,pow_succ]
  field_simp
  linarith only [e]

theorem sqrt_loss (ha : α ∈ Ioo (0:ℝ) (1/2)) (hk : (n+3)^2 ≤ 2*k) :
    sites n * (root α n - Real.sqrt (ratio2 α n k)) ≤ 1 := by
  have hx := root_nonneg ha n
  have hy := Real.sqrt_nonneg (ratio2 α n k)
  have he : Real.sqrt (ratio2 α n k) ≤ root α n :=
    (Real.sqrt_le_iff.mpr ⟨hx,ratio2_upper ha n k⟩)
  have h := ratio2_lower ha n k
  have ht : root α n ^ (2*k) ≤ 2^(n+3) * (Real.sqrt (ratio2 α n k))^(2*k) := by
    rw [pow_mul (Real.sqrt _),Real.sq_sqrt (ratio2_pos ha n k).le]
    exact h
  have hu := shorten hk hx hy (by exact one_le_pow₀ (by norm_num)) ht
  rw [sq (n+3)] at hu
  exact count_loss (by omega) hx hy (he.trans (root_le_one ha n)) hu

def score (α : ℝ) (n k : ℕ) : ℝ :=
  2^(n+2)*(1-2*α)^2 * (back (parameter α) n k / paths (parameter α) n k)

theorem score_eq (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    score α n k = sites n * (1 - gain α n k) := by
  have hp := ha.1
  have hn := sites_pos n
  have hl : (parameter α)^2 / factor (parameter α) n = (1-2*α)^2/sites n := by
    have hf := factor_pos (parameter_pos ha).le n
    rw [div_eq_div_iff hf.ne' hn.ne']
    unfold factor sites parameter
    field_simp
    ring
  rw [score,gain_eq ha,hl,sub_sub_cancel]
  field_simp

theorem root_eq (α : ℝ) (n : ℕ) : sites n * (1 - root α n) = 2*ringE α n := by
  rw [root,sites,sub_sub_cancel,mul_div_cancel₀ _ (by positivity)]

theorem score_bounds (ha : α ∈ Ioo (0:ℝ) (1/2)) (hk : (n+3)^2 ≤ 2*k) :
    2*ringE α n ≤ score α n (2*k) ∧ score α n (2*k) ≤ 4*ringE α n + 2 := by
  rw [score_eq ha]
  have hn := (sites_pos n).le
  have he := root_eq α n
  constructor
  · rw [← he]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (gain_upper ha n k) _) hn
  have h : 1 - gain α n (2*k) ≤ 2*(1-Real.sqrt (ratio2 α n k)) := by
    have hs := sq_nonneg (1 - Real.sqrt (ratio2 α n k))
    nlinarith only [hs,Real.sq_sqrt (ratio2_pos ha n k).le,ratio2_le_gain ha n k]
  linarith only [mul_le_mul_of_nonneg_left h hn,he,sqrt_loss ha hk]

end
end Theory.KitaevPauli.Ring.Endpoint
