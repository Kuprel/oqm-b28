import GreenPowerThreshold

/-!
# A sublinear number of inverse steps detects the full zero set
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.GreenPower
open UnsolvedTargets Single GreenRows
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {m k : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {label : Survival.Config n → ι} {Z V A B : Matrix ι ι ℝ}

def Short (n k d : ℕ) : Prop := 4^d ≤ n+3 ∧ n+3 ≤ d*k

theorem short_energy {d : ℕ} (ha : a ∈ Ioo (0:ℝ) (1/2)) (hs : Short n k d)
    (h : 1 ≤ score n k a) : ringE a n ≤ (2:ℝ)^d := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by
    intro he
    have ht := hs.2
    rw [he,mul_zero] at ht
    omega)
  apply finite_upper ha (by positivity) _ h hk
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) hs.2

theorem short_bound {d : ℕ} (ha : a ∈ Ioo (0:ℝ) (1/2)) (hs : Short n k d)
    (h : 1 ≤ score n k a) : (2:ℝ)^d * densityE a ≤ 10 := by
  have hN : (4:ℝ)^d ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast hs.1
  have hu := (abs_le.mp (KitaevLimit.ring_error (Ioo_subset_Icc_self ha) n)).1
  have h1 := mul_le_mul_of_nonneg_right hN (density_nonneg (Ioo_subset_Icc_self ha))
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow] at h1
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^d)
  linarith only [h1,hu,short_energy ha hs h,one_le_pow₀ (n := d) (show (1:ℝ) ≤ 2 by norm_num)]

theorem zero_of_short (ha : a ∈ Ioo (0:ℝ) (1/2))
    (h : ∀ m : ℕ, ∃ d ≥ m, ∃ n k, Short n k d ∧ 1 ≤ score n k a) :
    densityE a = 0 := by
  by_contra hn
  have hd := lt_of_le_of_ne (density_nonneg (Ioo_subset_Icc_self ha)) (Ne.symm hn)
  obtain ⟨m,hm⟩ := exists_nat_gt (10/densityE a)
  obtain ⟨d,hdm,n,k,hs,ht⟩ := h m
  have hle : (m:ℝ) ≤ 2^d := by exact_mod_cast hdm.trans (Nat.lt_two_pow_self (n := d)).le
  exact ((div_lt_iff₀ hd).mp (hm.trans_le hle)).not_ge (short_bound ha hs ht)

theorem schedule {d : ℕ} (hd : 0 < d) : Short (4^d-3) ((4^d+d-1)/d) d := by
  have h : 3 ≤ 4^d := by
    have : 4^1 ≤ (4:ℕ)^d := Nat.pow_le_pow_right (by omega) hd
    omega
  unfold Short
  rw [Nat.sub_add_cancel h]
  have u := Nat.mod_lt (4^d+d-1) hd
  have v := Nat.mod_add_div (4^d+d-1) d
  omega

theorem short_iff (ha : a ∈ Ioo (0:ℝ) (1/2)) :
    densityE a = 0 ↔ ∀ d : ℕ, 0 < d → 1 ≤ score (4^d-3) ((4^d+d-1)/d) a := by
  constructor
  · intro h d _
    exact (one_le_pow₀ (show (1:ℝ) ≤ 4/3 by norm_num)).trans (large_score ha h _ _)
  intro h
  apply zero_of_short ha
  intro m
  exact ⟨m+1,by omega,_,_,schedule (by omega),h _ (by omega)⟩

end
end Theory.KitaevPauli.Ring.GreenPower
