import TrailSquare

/-!
# A single sample bounds the total periodic energy
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Trail
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Hit Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

theorem sample_bound (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    sample α n ≤ root α n ^ (2*halfLength n) := law_decay ha n _

theorem root_pos (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) : 0 < root α n := by
  apply lt_of_lt_of_le _ (constant_test ha n)
  nlinarith [ha.1,ha.2]

theorem log_sample (ha : α ∈ Ioo (0:ℝ) (1/2)) (hc : 0 < c)
    (hs : c^(n+3) ≤ sample α n) :
    ((2*halfLength n:ℕ):ℝ) * (1-root α n) ≤ ((n+3:ℕ):ℝ) * (-Real.log c) := by
  have he := Real.log_le_log (pow_pos hc _) (hs.trans (sample_bound ha n))
  rw [Real.log_pow,Real.log_pow] at he
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (root_pos ha n))
    (show 0 ≤ ((2*halfLength n:ℕ):ℝ) by positivity)
  linarith only [he,hh]

theorem pass_energy (ha : α ∈ Ioo (0:ℝ) (1/2)) (hs : Pass α n)
    (hn : 64 ≤ n+3) : ringE α n < 78/25 := by
  rw [Pass,pow_mul] at hs
  have hh := log_sample ha (by positivity) hs
  rw [Real.log_pow,one_div,Real.log_inv] at hh
  have ht : 9*Real.log 2 < 6.2384 := by linarith only [Real.log_two_lt_d9]
  have hu : ((2*halfLength n:ℕ):ℝ)*(1-root α n) < ((n+3:ℕ):ℝ)*6.2384 := by
    push_cast at hh ⊢
    apply hh.trans_lt
    have e : 0 < (n:ℝ)+3 := by positivity
    linarith only [mul_lt_mul_of_pos_left ht e]
  have hz : (((n+3:ℕ):ℝ))^2 ≤ ((2*halfLength n:ℕ):ℝ)+1 := by
    exact_mod_cast (half_bounds n).2
  have hl : (64:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast hn
  have hm : (64:ℝ)^2 ≤ ((n+3:ℕ):ℝ)^2 := pow_le_pow_left₀ (by norm_num) hl _
  rw [root,sub_sub_cancel,← mul_div_assoc,div_lt_iff₀ (by positivity)] at hu
  by_contra! he
  have h0 : (0:ℝ) ≤ ((2*halfLength n:ℕ):ℝ) := by positivity
  linarith only [hu,hz,hm,mul_le_mul_of_nonneg_left he h0]

theorem pass_density (ha : α ∈ Ioo (0:ℝ) (1/2)) (hs : Pass α n)
    (hn : 64 ≤ n+3) : ((n+3:ℕ):ℝ)*densityE α < 337/100 := by
  have hh := abs_le.mp (KitaevBlock.Tilt.quarter n (Ioo_subset_Icc_self ha))
  linarith only [hh.1,pass_energy ha hs hn]

theorem zero_iff (ha : α ∈ Icc (23/50:ℝ) (47/100)) :
    densityE α = 0 ↔ ∀ m : ℕ, ∃ n ≥ m, Pass α n := by
  refine ⟨fun he m => ⟨m+417,by omega,pass_of_zero ha he (by omega)⟩,fun hs => ?_⟩
  have ht := (window ha).1
  rcases (density_nonneg (Ioo_subset_Icc_self ht)).eq_or_lt with h|h
  · exact h.symm
  obtain ⟨m,hm⟩ := exists_nat_gt (337/100/densityE α)
  obtain ⟨n,hn,hp⟩ := hs (m+64)
  have hu : (m:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (by omega : m ≤ n+3)
  exact False.elim ((pass_density ht hp (by omega)).not_ge
    ((div_lt_iff₀ h).mp (hm.trans_le hu)).le)

end
end Theory.KitaevPauli.Ring.Trail
