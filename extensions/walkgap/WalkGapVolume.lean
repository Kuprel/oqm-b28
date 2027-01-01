import WalkGapCost

/-!
# The uniform mode stays small through one hundred times the squared size
-/

set_option autoImplicit false
set_option maxHeartbeats 480000
namespace Theory.KitaevPauli.Ring.WalkGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Forward
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

theorem factor_bound (hs : 0 ≤ s) (h : 0 ≤ 1 - 3*s)
    (hm : (m:ℝ) * (3*s) ≤ 1/6) :
    (1+3*s)^m ≤ (6:ℝ)/5 := by
  have h1 : (5/6:ℝ) ≤ (1 - 3*s)^m := by
    have hx := one_add_mul_le_pow (a := -(3*s)) (by linarith) m
    rw [← sub_eq_add_neg] at hx
    linarith only [hm,hx]
  have h2 : (1-3*s)^m * (1+3*s)^m ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) (by nlinarith only [sq_nonneg s])
  linarith only [h2,mul_le_mul_of_nonneg_right h1
    (show 0 ≤ (1+3*s)^m by positivity)]

theorem factor_short (hs : 0 ≤ s) (hb : 1998 * s * sites n ≤ 1) :
    (1+3*s)^(100*(n+3)) ≤ (6:ℝ)/5 := by
  have he := mul_le_mul_of_nonneg_left (sites_lb n) hs
  refine factor_bound hs (by linarith only [hb,he]) ?_
  rw [Nat.cast_mul,← show sites n = ((n+3 : ℕ) : ℝ) from rfl]
  norm_num only [Nat.cast_ofNat]
  linarith only [hb]

theorem factor_long (hs : 0 ≤ s) (hb : 1998 * s * sites n ≤ 1)
    (hk : k ≤ 100*(n+3)^2) :
    (1+3*s)^k ≤ (6/5:ℝ)^(n+3) := by
  refine le_trans (pow_le_pow_right₀ (by linarith : 1 ≤ 1+3*s) hk) ?_
  rw [pow_two,← mul_assoc,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (factor_short hs hb) _

theorem excess_volume (hN : 128 ≤ N) :
    20000 * (N:ℝ)^3 * (3/2:ℝ)^N ≤ 2^N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hl : (128:ℝ) ≤ m := by exact_mod_cast hm
    have h : ((m:ℝ)+1)^3 ≤ 4/3 * m^3 := by
      have ha := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ m+1)
        (by linarith only [hl] : (m:ℝ)+1 ≤ 129/128*m) 3
      rw [mul_pow] at ha
      linarith only [ha, pow_nonneg (by positivity : 0 ≤ (m:ℝ)) 3]
    rw [Nat.cast_succ,pow_succ (3/2:ℝ),pow_succ (2:ℝ)]
    linarith only [ih,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (3/2:ℝ)^m)]

theorem uniform_volume (hn : 512 < n+3) (hs : 0 ≤ s)
    (hb : 1998 * s * sites n ≤ 1) (hk : k ≤ 100*(n+3)^2) :
    ((k:ℝ) * (1+3*s)^k * sites n)^2 / (2:ℝ)^(n+2) ≤ sites n ^ 3 := by
  have hp := sites_pos n
  have h1 : (k:ℝ) ≤ 100 * sites n ^ 2 := by unfold sites; exact_mod_cast hk
  have h2 := factor_long hs hb hk
  have h3 : ((1+3*s)^k)^2 ≤ (3/2:ℝ)^(n+3) := by
    refine le_trans (pow_le_pow_left₀ (by positivity) h2 2) ?_
    rw [← pow_mul,mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hv : 20000 * sites n^3 * (3/2:ℝ)^(n+3) ≤ (2:ℝ)^(n+2)*2 := by
    rw [← pow_succ]
    exact excess_volume (by omega)
  rw [div_le_iff₀ (by positivity),mul_pow,mul_pow]
  calc
    _ ≤ (100 * sites n ^ 2)^2 * (3/2:ℝ)^(n+3) * sites n ^ 2 := by
      gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hv (pow_nonneg hp.le 3)]

end
end Theory.KitaevPauli.Ring.WalkGap
