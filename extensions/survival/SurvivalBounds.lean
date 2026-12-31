import SurvivalState

/-!
# A finite-size estimate from a single sum over paths

There are at most 2^N initial states. This exponential loss in the
estimate costs at most half a unit of total energy after N^2 steps.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Theory.KitaevPauli.Ring.Survival
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k : ℕ} {a b r s t c d p K x y α β : ℝ}

def paths (s : ℝ) (n k : ℕ) := total ((kernel s n)^k)

def mass (α : ℝ) (n k : ℕ) :=
  paths (parameter α) n k / (factor (parameter α) n)^k

theorem root_nonneg (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) : 0 ≤ root α n := by
  obtain ⟨u,hu,he⟩ := eigen ha n
  have hf := factor_pos (parameter_pos ha).le n
  let v : Config n := ⟨ref n,ref_neg n⟩
  apply nonneg_of_mul_nonneg_right _ hf
  apply nonneg_of_mul_nonneg_left _ (hu v)
  change 0 ≤ ((factor (parameter α) n * root α n) • u) v
  rw [← he]
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (kernel_nonneg (parameter_pos ha).le n v j) (hu j).le

theorem root_le_one (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) : root α n ≤ 1 := by
  exact sub_le_self _ (div_nonneg (mul_nonneg (by norm_num)
    (energy_pos (by omega) ha (ring_ground α n)).le) (by positivity))

theorem card_bound (n : ℕ) : (Fintype.card (Config n) : ℝ) ≤ 2^(n+3) := by
  have h := Fintype.card_subtype_le (negative (N := n+3))
  change _ ≤ Fintype.card (Fin (n+3) → Fin 2) at h
  rw [Fintype.card_fun, Fintype.card_fin,Fintype.card_fin] at h
  exact_mod_cast h

theorem mass_bounds (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    root α n ^ k ≤ mass α n k ∧ mass α n k ≤ 2^(n+3) * root α n ^ k := by
  obtain ⟨u,hu,he⟩ := eigen ha n
  have hp := (parameter_pos ha).le
  have hf := factor_pos hp n
  have hr := root_nonneg ha n
  have h := power_bounds hu (fun i => (hu i).le) ⟨⟨ref n,ref_neg n⟩,hu _⟩ (mul_nonneg hf.le hr) (kernel_nonneg hp n)
    (kernel_symm _ _) he.le he k
  rw [mul_pow,mul_comm (factor _ _ ^ k)] at h
  unfold mass paths
  rw [le_div_iff₀ (pow_pos hf k), div_le_iff₀ (pow_pos hf k)]
  refine ⟨h.1, h.2.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (card_bound n) (by positivity)

theorem count_loss {N : ℕ} (hN : 0 < N) (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h : x^(N*N) ≤ 2^N*y^(N*N)) : N*(x-y) ≤ 1 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [pow_mul,pow_mul,← mul_pow] at h
  have e := (pow_le_pow_iff_left₀ (pow_nonneg hx N) (by positivity) hN.ne').mp h
  have he : (2:ℝ) ≤ (1+1/N)^N := by
    have hv := one_add_mul_le_pow (a := (1:ℝ)/N) (by linarith [one_div_pos.mpr hn]) N
    rwa [mul_one_div_cancel hn.ne',show (1:ℝ)+1 = 2 by norm_num] at hv
  have hb : x ≤ (1+1/N)*y := by
    apply (pow_le_pow_iff_left₀ hx (by positivity) hN.ne').mp
    rw [mul_pow]
    exact e.trans (mul_le_mul_of_nonneg_right he (pow_nonneg hy _))
  have hv : N*((1+1/(N:ℝ))*y-y) = y := by field_simp; ring
  linarith only [hv,hy',mul_le_mul_of_nonneg_left hb hn.le]

theorem finite (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (h : mass α n ((n+3)^2) ≤ mass β n ((n+3)^2)) :
    ringE β n ≤ ringE α n + 1/2 := by
  have hu := (mass_bounds ha n _).1.trans (h.trans (mass_bounds hb n _).2)
  rw [sq (n+3)] at hu
  have he := count_loss (by omega) (root_nonneg ha n) (root_nonneg hb n) (root_le_one hb n) hu
  unfold root at he
  have eqn : ((n+3:ℕ):ℝ) * ((1-2*ringE α n / ((n+3:ℕ):ℝ)) -
      (1-2*ringE β n / ((n+3:ℕ):ℝ))) = 2*ringE β n - 2*ringE α n := by
    field_simp
    ring
  rw [eqn] at he
  linarith

end
end Theory.KitaevPauli.Ring.Survival
