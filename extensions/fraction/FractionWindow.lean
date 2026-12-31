import FractionMoment

/-!
# One gain at any length exceeding a multiple of the size
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevPauli.Ring.Fraction
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Terminal
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem scale_loss {m N : ℕ} (hm : 0 < m) (hn : 0 < N) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hy' : y ≤ 1) (h : x^(N*m) ≤ 2^N*y^(N*m)) : m*(x-y) ≤ 1 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [Nat.mul_comm,pow_mul,pow_mul,← mul_pow] at h
  have e := (pow_le_pow_iff_left₀ (pow_nonneg hx m) (by positivity) hn.ne').mp h
  have he : (2:ℝ) ≤ (1+1/m)^m := by
    have hv := one_add_mul_le_pow (a := (1:ℝ)/m) (by linarith [one_div_pos.mpr hp]) m
    rwa [mul_one_div_cancel hp.ne',show (1:ℝ)+1 = 2 by norm_num] at hv
  have hb : x ≤ (1+1/m)*y := by
    apply (pow_le_pow_iff_left₀ hx (by positivity) hm.ne').mp
    rw [mul_pow]
    exact e.trans (mul_le_mul_of_nonneg_right he (pow_nonneg hy _))
  have hv : m*((1+1/(m:ℝ))*y-y) = y := by field_simp; ring
  linarith only [hv,hy',mul_le_mul_of_nonneg_left hb hp.le]

theorem envelope (ha : α ∈ Ioo (0:ℝ) (1/2)) (hm : 0 < m) (hk : (n+3)*m ≤ 2*k) :
    m * (root α n - Real.sqrt (ratio2 α n k)) ≤ 1 := by
  have hx := root_nonneg ha n
  have hy := Real.sqrt_nonneg (ratio2 α n k)
  have he : Real.sqrt (ratio2 α n k) ≤ root α n :=
    (Real.sqrt_le_iff.mpr ⟨hx,ratio2_upper ha n k⟩)
  have h : root α n ^ (2*k) ≤ 2^(n+3)*(Real.sqrt (ratio2 α n k))^(2*k) := by
    rw [pow_mul (Real.sqrt _),Real.sq_sqrt (ratio2_pos ha n k).le]
    exact ratio2_lower ha n k
  exact scale_loss hm (by omega) hx hy (he.trans (root_le_one ha n))
    (shorten hk hx hy (by exact one_le_pow₀ (by norm_num)) h)

theorem window (ha : α ∈ Ioo (0:ℝ) (1/2)) (hm : 0 < m) (hk : (n+3)*m ≤ 2*k) :
    m*(root α n - gain α n (2*k)) ≤ 7 ∧
    m*(root α n - gain α n (2*k+1)) ≤ 2 ∧
    m*(gain α n (2*k+1) - root α n) ≤ 5 := by
  have hx := root_nonneg ha n
  have he : Real.sqrt (ratio2 α n k) ≤ root α n :=
    (Real.sqrt_le_iff.mpr ⟨hx,ratio2_upper ha n k⟩)
  have h := Real.sq_sqrt (ratio2_pos ha n k).le
  obtain ⟨h0,h1,h2⟩ := moment_bounds (floor_pos ha n) (gain_pos ha n (2*k)) (floor_gain ha n (2*k))
    (gain_upper ha n k) he (h.trans (two_steps ha n k)) (h.trans_le (ratio_moment ha n k))
  have e := envelope ha hm hk
  have hp := Nat.cast_nonneg (α := ℝ) m
  refine ⟨?_,?_,?_⟩
  · linarith only [e,mul_le_mul_of_nonneg_left h0 hp]
  · linarith only [e,mul_le_mul_of_nonneg_left h1 hp]
  linarith only [e,mul_le_mul_of_nonneg_left h2 hp]

theorem both (ha : α ∈ Ioo (0:ℝ) (1/2)) (hm : 0 < m) (hk : (n+3)*m < l) :
    m*(root α n - gain α n l) ≤ 7 ∧ m*(gain α n l - root α n) ≤ 5 := by
  let k := l/2
  have h : l = 2*k ∨ l = 2*k+1 := by unfold k; omega
  have hw := window ha hm (show (n+3)*m ≤ 2*k by omega)
  rcases h with h|h <;> rw [h]
  · exact ⟨hw.1,(mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (sub_nonpos.mpr (gain_upper ha n _))).trans (by norm_num)⟩
  exact ⟨hw.2.1.trans (by norm_num),hw.2.2⟩

end
end Theory.KitaevPauli.Ring.Fraction
