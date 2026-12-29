import CountGrid
import Kitaev.Cut.PackSound

/-! Rational row checks at the 801 possible counts. For a fixed count,
the expression that pays for the right cell is affine in its column.
Two rational tests bound its intercept and slope. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count
open Pack
noncomputable section

structure Spec where
  (l shift high mu L : ℚ)
  (E w d ν δ c C : ℚ)
  hl : 0 ≤ l
  hs : 0 ≤ shift
  hh : 0 ≤ high
  hm : 0 ≤ mu
  top : 0 ≤ (1 + l*(high+shift)*(l*shift))^2 - (l*(high+shift) - l*shift)^2

def uq (U : Code) (k : ℕ) : ℚ := (U k : ℚ)/2^24
def ur (U : Code) (k : ℕ) : ℝ := (uq U k : ℝ)

namespace Spec
variable (S : Spec)

def P : Ramp0.Par where
  a₀ := -(S.shift:ℝ)
  a₁ := 0
  a₂ := S.high
  l := S.l
  mu := S.mu
  tu := 0
  lu := 0
  h01 := neg_nonpos.mpr (by exact_mod_cast S.hs)
  h0 := le_rfl
  h12 := by exact_mod_cast S.hh
  hl := by exact_mod_cast S.hl
  hu := le_rfl
  hm := by exact_mod_cast S.hm
  top := by
    rw [Ramp0.cs, sub_neg_eq_add, sub_neg_eq_add, zero_add]
    exact div_nonneg (by exact_mod_cast S.top) (by positivity)

def x (k : ℕ) : ℚ := S.l * (min S.high ((k:ℚ)/800) + S.shift)
def sn (k : ℕ) : ℚ :=
  let a := S.l*S.shift
  let b := S.x k
  2*(b-a)*(1+b*a)/((1+b^2)*(1+a^2))

def wt (k : ℕ) : ℚ := S.sn k ^ 2
def pay (U : Code) (k : ℕ) : ℚ := S.mu * ((1-uq U k ^ 2)/(1+uq U k ^ 2))^2
def rho : ℚ := 13/640000
def factor : ℚ :=
  1 + rho*S.C*(2*S.l)^2*(1+2*S.l^2*(rho*S.C)) + S.C*S.mu*(1+4*S.L^2*(rho*S.C))
def loss (U : Code) (k : ℕ) : ℚ :=
  (800*(S.ν+S.δ*((k:ℚ)/800)) + S.c) *
    (rho*(4*S.l^2/(1+S.x k ^ 2)^2) + S.pay U k +
      rho*(rho*S.C*(2*S.l)^2*(2*S.l^2) + S.C*S.mu*(4*S.L^2)))

def rowOK (U A B : Code) (k : ℕ) : Bool :=
  decide (uq U k ≤ 1) &&
  (decide (|uq U (min (k+1) 800) - uq U k| ≤ S.L/800) &&
  (decide (S.wt k ≤ S.pay U k * k) &&
  (decide (S.factor * ((A k:ℚ)/2^40-1) ≤
    S.wt k * (S.E*(199/200) - S.w - S.d*(800-((k:ℚ)+1)/2)) - S.loss U k) &&
   decide (S.wt k * (S.E/200) ≤ S.factor * ((B k:ℚ)/2^40)))))

def cellOK (VC A B : Code) (k q : ℕ) : Bool :=
  Nat.ble (Nat.add 549755813888 (Nat.add (Nat.mul (dig (VC q) (min (k/4) 199)) 8388608)
    (Nat.mul q (B k)))) (A k)

theorem x_eq (k : ℕ) : (S.x k:ℝ) = S.P.X (k/800) := by
  have h : 0 ≤ (S.high:ℝ) := by exact_mod_cast S.hh
  simp only [x, P, Ramp0.Par.X, Ramp0.Par.cl]
  push_cast
  rw [max_eq_right (le_min h (by positivity)), sub_neg_eq_add]

theorem sn_eq (k : ℕ) : (S.sn k:ℝ) = S.P.s (k/800) := by
  rw [sn, Ramp0.Par.s, Ramp0.sn, ← S.x_eq]
  simp only [Ramp0.Par.x₁, P]
  push_cast
  ring

theorem factor_eq :
    (S.factor:ℝ) = 1 + 13/((800:ℕ):ℝ)^2*(S.C:ℝ)*(2*S.P.l)^2*
      (1+2*S.P.l^2*(13/((800:ℕ):ℝ)^2*(S.C:ℝ))) +
      (S.C:ℝ)*(√S.P.mu)^2*(1+4*(S.L:ℝ)^2*(13/((800:ℕ):ℝ)^2*(S.C:ℝ))) := by
  rw [Real.sq_sqrt S.P.hm]
  simp only [factor, rho, P]
  push_cast
  ring

variable {S} {U A B VC : Code} (rows : ∀ k < 801, S.rowOK U A B k = true)

include rows in
theorem profile : Profile (ur U) S.L := by
  have step : ∀ k < 801, |ur U (min (k+1) 800) - ur U k| ≤ (S.L:ℝ)/800 := by
    intro k hk
    have h := rows k hk
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold ur
    exact_mod_cast h.2.1
  refine ⟨?_,?_,fun k hk => by simpa only [min_eq_left (show k+1 ≤ 800 by omega)] using step k (by omega)⟩
  · have := (abs_nonneg _).trans (step 0 (by norm_num))
    linarith
  · intro k hk
    have h := rows k hk
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨by unfold ur uq; positivity, ?_⟩
    unfold ur
    exact_mod_cast h.1

theorem pay_eq (h : Profile (ur U) S.L) {k : ℕ} (hk : k < 801) :
    (S.pay U k:ℝ) = (√S.P.mu * Profile.g (ur U) S.L 0 (k/800))^2 := by
  rw [h.g_at hk, mul_pow, Real.sq_sqrt S.P.hm, pay]
  unfold ur
  push_cast
  rfl

include rows in
theorem covers {k : ℕ} (hk : k < 801) :
    S.P.s (k/800)^2 ≤ (√S.P.mu * Profile.g (ur U) S.L 0 (k/800))^2 *
      ((k:ℝ)/800*((800:ℕ):ℝ)) := by
  have h := rows k hk
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← pay_eq (profile rows) hk, ← S.sn_eq, show (k:ℝ)/800*((800:ℕ):ℝ) = k by push_cast; ring]
  have a := h.2.2.1
  unfold wt at a
  exact_mod_cast a

theorem cell_le_value {k q : ℕ} (h : cellOK VC A B k q = true) :
    val (dig (VC q) (min (k/4) 199)) ≤
      (A k:ℝ)/2^40 - 1 - q*((B k:ℝ)/2^40) := by
  have i : 549755813888 + (dig (VC q) (min (k/4) 199)*8388608 + q*(B k)) ≤ A k :=
    Nat.le_of_ble_eq_true h
  have t : (549755813888:ℝ) + ((dig (VC q) (min (k/4) 199):ℝ)*8388608 + q*(B k:ℝ)) ≤ A k :=
    by exact_mod_cast i
  unfold val
  linarith

include rows in
theorem bound (cells : ∀ k < 801, ∀ q < 200, cellOK VC A B k q = true)
    (en : 0 ≤ (S.E:ℝ)) (fac : 0 ≤ (S.factor:ℝ)) {k : ℕ} (hk : k < 801)
    {y : ℝ} (hy : y ≤ 1) :
    val (dig (VC (cell 200 y)) (cell 200 (k/800))) * (S.factor:ℝ) ≤
    S.P.s (k/800)^2 * ((S.E:ℝ)*(1-y) - S.w - S.d*(800-((k:ℝ)+1)/2)) - S.loss U k := by
  set q := cell 200 y
  have h := rows k hk
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have h₁ := h.2.2.2.1
  have h₂ := h.2.2.2.2
  have a : (S.factor:ℝ) * ((A k:ℝ)/2^40-1) ≤
      (S.wt k:ℝ) * ((S.E:ℝ)*(199/200) - S.w - S.d*(800-((k:ℝ)+1)/2)) - S.loss U k :=
    by have t := (Rat.cast_le (K := ℝ)).mpr h₁; push_cast at t; exact t
  have b : (S.wt k:ℝ) * ((S.E:ℝ)/200) ≤ (S.factor:ℝ) * ((B k:ℝ)/2^40) :=
    by have t := (Rat.cast_le (K := ℝ)).mpr h₂; push_cast at t; exact t
  have c := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) q)
  have d : (S.wt k:ℝ) = S.P.s (k/800)^2 := by rw [wt, Rat.cast_pow, sn_eq]
  have right : 200*y ≤ (q:ℝ)+1 := by
    have r := le_cell (N := 200) (by norm_num) hy
    push_cast at r
    exact r
  have gain := mul_le_mul_of_nonneg_left right
    (mul_nonneg (show 0 ≤ (S.wt k:ℝ) by rw [d]; positivity) en)
  rw [cell_count, ← d]
  refine (mul_le_mul_of_nonneg_right (cell_le_value (cells k hk q (cell_lt (by norm_num) _))) fac).trans ?_
  linarith only [a,c,gain]

theorem loss_eq (h : Profile (ur U) S.L) {k : ℕ} (hk : k < 801) :
    (S.loss U k:ℝ) =
      (800*((S.ν:ℝ) + S.δ*((k:ℝ)/800)) + S.c) *
        (13/((800:ℕ):ℝ)^2*(2*S.P.l*S.P.f 0 (k/800))^2 +
         (√S.P.mu * Profile.g (ur U) S.L 0 (k/800))^2 +
         13/((800:ℕ):ℝ)^2*(13/((800:ℕ):ℝ)^2*(S.C:ℝ)*(2*S.P.l)^2*(2*S.P.l^2) +
           (S.C:ℝ)*(√S.P.mu)^2*(4*(S.L:ℝ)^2))) := by
  rw [S.P.f_sq, ← S.x_eq, ← pay_eq h hk, Real.sq_sqrt S.P.hm, loss]
  simp only [rho, P]
  push_cast
  ring

end Spec
end
end Theory.KitaevCut.Count
