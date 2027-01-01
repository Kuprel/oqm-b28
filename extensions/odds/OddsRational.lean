import OddsTest

/-!
# A division of natural numbers for any rational coupling
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Odds
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band Moving
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

def numerator (n a b : ℕ) := (4*n-2)*a*b+2*(n+1)*a^2
def denominator (n a b : ℕ) := (4*n+2)*b^2 + (4*n-2)*a*b + (n+1)*a^2
def column (n a b k : ℕ) := (numerator n a b * k) / denominator n a b

theorem point_rational (hn : 0 < n) {a b : ℕ} (hb : 0 < b) :
    point n ((a:ℝ)/b) = (numerator n a b:ℝ) / denominator n a b := by
  have h2 : 2 ≤ 4*n := by omega
  have h : (b:ℝ)^2 ≠ 0 := by positivity
  unfold point total first second last numerator denominator
  push_cast [Nat.cast_sub h2]
  conv_lhs => rw [← mul_div_mul_right _ _ h]
  congr 1 <;> field_simp

theorem column_eq (hn : 0 < n) {a b : ℕ} (hb : 0 < b) (k : ℕ) :
    indexAt (point n ((a:ℝ)/b)) k = column n a b k := by
  rw [indexAt,point_rational hn hb,div_mul_eq_mul_div,← Nat.cast_mul,column]
  rw [Nat.floor_div_natCast,Nat.floor_natCast]

theorem integer {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    bulk ((a:ℝ)/b) = 0 ↔
    ∀ n : ℕ, 0 < n → ∀ᶠ k in atTop,
      initial n k (column n a b k) < nextHome n k (column n a b k) := by
  have hb := ha.trans hab
  have hr : 0 < (a:ℝ)/b := by positivity
  have hu : (a:ℝ)/b < 1 := (div_lt_one (by positivity)).mpr (Nat.cast_lt.mpr hab)
  rw [exact_all hr hu]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  unfold test
  simp_rw [column_eq hn hb]

end
end Theory.KitaevCut.Odds
