import BoxRiseMass

/-!
# Energy density is bounded by logarithmic losses
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.BoxRise
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo Filter Boxes PathGap
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Real

theorem Relaxed.bound {F : ℕ} (h : Relaxed n (Central.index n α) F)
    (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hF : 0 < F) :
    4*((n+3:ℕ):ℝ)^2*densityE α < 51*((n+3:ℕ):ℝ) + log F := by
  have hf : (1:ℝ) ≤ F := by exact_mod_cast hF
  have hn : (0:ℝ) < ((n+3:ℕ):ℝ) := by positivity
  rcases ha.2.eq_or_lt with he|hr
  · rw [he,density_half,mul_zero]
    exact add_pos_of_pos_of_nonneg (by positivity) (log_nonneg hf)
  have hg : α ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith [ha.1],hr⟩
  have hm := log_le_log (by norm_num) (h.mass_lower hg ha.1)
  rw [log_one,log_mul (by positivity) (mass_pos' hg _ _).ne',
    log_mul (by positivity) (by positivity),log_pow,Nat.cast_mul,Nat.cast_ofNat] at hm
  have hl := log_double hg n
  have he := (abs_le.mp (Theory.KitaevBlock.Tilt.quarter n (Ioo_subset_Icc_self hg))).1
  have hw := mul_le_mul_of_nonneg_left he hn.le
  have ht := mul_lt_mul_of_pos_left log_two_lt_d9 hn
  linarith only [hm,hl,hw,ht,hn]

theorem energy (ha : α ∈ Icc (23/50:ℝ) (1/2)) (hz : densityE α = 0)
    (hb : β ∈ Icc α (1/2:ℝ)) (n : ℕ) :
    4*((n+3:ℕ):ℝ)^2*densityE β < 51*((n+3:ℕ):ℝ) +
      2*(count n (width n):ℝ)*log (2*(trials n:ℝ)) := by
  have hx : α ∈ Icc (11/24:ℝ) (1/2) := ⟨by linarith [ha.1],ha.2⟩
  have hd := diagonal (Central.index_anti n hb.1) (window_bound ha.1 ha.2 n)
  have ht := down (pass_of_zero hx hz n) (trials_ge (Central.index_lt n
    (Central.transform_mem hx)).le) hd
  have he := ht.bound ⟨hx.1.trans hb.1,hb.2⟩ (cost_pos n _)
  rw [cost,Nat.cast_pow,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,log_pow,log_pow,
    Nat.cast_ofNat] at he
  exact he.trans_eq (by ring)

theorem many (ha : α ∈ Icc (23/50:ℝ) (1/2)) (hz : densityE α = 0)
    (hb : β ∈ Icc α (1/2:ℝ)) (n : ℕ) (ht : 26 ≤ ((n+3:ℕ):ℝ)*densityE β) :
    ((n+3:ℕ):ℝ)^2*densityE β < (count n (width n):ℝ)*log (2*(trials n:ℝ)) := by
  have hn : (0:ℝ) < ((n+3:ℕ):ℝ) := by positivity
  linarith only [energy ha hz hb n,mul_le_mul_of_nonneg_left ht hn.le,hn]

end
end Theory.KitaevPauli.Ring.BoxRise
