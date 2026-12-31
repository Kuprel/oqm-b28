import TrailMass

/-!
# Every order of a subset of flips reaches a singleton or stops earlier
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Trail
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Hit Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

def fee (α : ℝ) (n k : ℕ) := (k.factorial:ℝ) * (cost α / ((n+3:ℕ):ℝ))^k

theorem fee_nn (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) : 0 ≤ fee α n k :=
  mul_nonneg (by positivity) (pow_nonneg (div_nonneg (cost_mem ha).1.le (by positivity)) k)

theorem fee_next (α : ℝ) (n k : ℕ) :
    fee α n (k+1) = ((k+1:ℕ):ℝ) * (cost α / ((n+3:ℕ):ℝ)) * fee α n k := by
  simp only [fee,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  ring

theorem fee_dec (ha : α ∈ Ioo (0:ℝ) (1/2)) (hk : k ≤ m) (hm : m ≤ n+3) :
    fee α n m ≤ fee α n k := by
  induction m,hk using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    rw [fee_next]
    apply le_trans _ (ih (by omega))
    apply mul_le_of_le_one_left (fee_nn ha _ _)
    rw [← mul_div_assoc,div_le_one (by positivity)]
    exact le_trans (mul_le_of_le_one_right (by positivity) (cost_mem ha).2.le) (by exact_mod_cast hm)

theorem fee_small (ha : α ∈ Ioo (0:ℝ) (1/2)) (hk : k ≤ n+3) :
    fee α n k ≤ 1 := by
  simpa [fee] using fee_dec ha (Nat.zero_le k) hk

theorem factorial_bound (N : ℕ) : (N:ℝ)^N ≤ 3^N * N.factorial := by
  have h : 0 < (N.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  apply (div_le_iff₀ h).mp
  apply le_trans (Real.pow_div_factorial_le_exp N (by positivity) N)
  have he := Real.exp_natCast_mul N 1
  rw [mul_one] at he
  rw [he]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) N

theorem fee_lower (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    (cost α / 3)^(n+3) ≤ fee α n (n+3) := by
  have hh := (cost_mem ha).1
  rw [fee,div_pow,div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_comm _ (cost α ^ _),mul_assoc]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_left (factorial_bound (n+3)) (pow_nonneg hh.le (n+3))

theorem fee_route (ha : α ∈ Ioo (0:ℝ) (1/2)) (he : T.card = k) (hu : u.1 = route T) :
    fee α n k ≤ amount α n k u := by
  induction k generalizing T u with
  | zero =>
    obtain rfl := Finset.card_eq_zero.mp he
    have h : u = point 0 := Subtype.ext (by simpa [route] using hu)
    rw [h,amount_point]
    exact fee_small ha (by omega)
  | succ k ih =>
    rcases single_cases u with ⟨i,rfl⟩|hx
    · rw [amount_point]
      have h := Finset.card_le_univ T
      rw [Fintype.card_fin,he] at h
      exact fee_small ha h
    rw [amount_next hx,fee_next,← he]
    apply step_lower ha (amount_nn ha n k)
    intro i hi
    apply ih (T := T.erase i)
    · rw [Finset.card_erase_of_mem hi,he];omega
    change pairFlip (i+1) u.1 = _
    rw [hu,drop i hi]

theorem price (ha : α ∈ Ioo (0:ℝ) (1/2)) (u : Config n) :
    (cost α / 3)^(n+3) ≤ amount α n (n+3) u := by
  obtain ⟨T,hT⟩ := routes u
  have hk := Finset.card_le_univ T
  rw [Fintype.card_fin] at hk
  exact (fee_lower ha n).trans ((fee_dec ha hk le_rfl).trans
    ((fee_route ha rfl hT).trans (amount_mono ha n hk _)))

end
end Theory.KitaevPauli.Ring.Trail
