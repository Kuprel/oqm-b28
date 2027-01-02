import QuadraticCountsWindow

/-! Put the two weights at their respective central counts. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.QuadraticCounts
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open Insertions
open TiltedReturns
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}
variable {a b r t : ℝ}

theorem small_odds (hi : 2*(i+1) ≤ k) :
    (k:ℝ)*odds (k-1) i ≤ 2*(i:ℝ) := by
  have he := odds_eq (show i < k-1 by omega)
  have h0 : (k:ℝ) ≤ 2*(((k-1:ℕ):ℝ)-i) := by
    have h1 : (k:ℝ)+2*i ≤ 2*((k-1:ℕ):ℝ) := by
      exact_mod_cast (show k+2*i ≤ 2*(k-1) by omega)
    linarith
  linarith only [he,mul_le_mul_of_nonneg_right h0 (odds_pos (show i < k-1 by omega))]

theorem enough_steps (hn : 256 ≤ n) (hm : 4*m^2 ≤ n+3) (hi : i ≤ m^2) :
    2*(i+1) ≤ (n+3)^2 := by
  have h0 : n+3 ≤ (n+3)^2 := by nlinarith
  omega

theorem combined (hn : 256 ≤ n) (hm : 4*m^2 ≤ n+3) (hi : i ≤ m^2) (hj : j ≤ m^2) :
    (n+3:ℝ)^2*(odds ((n+3)^2-1) i + odds ((n+3)^2-1) j) ≤ 4*(m:ℝ)^2 := by
  have hh := add_le_add (small_odds (enough_steps hn hm hi)) (small_odds (enough_steps hn hm hj))
  push_cast at hh
  have hi' : (i:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hi
  have hj' : (j:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hj
  linarith only [hh,hi',hj']

theorem weight_cost (hn : 256 ≤ n) (hp : 0 < m) (hm : 4*m^2 ≤ n+3) (hi : i ≤ m^2) (hj : j ≤ m^2) :
    (∑ r ∈ Finset.range ((n+3)^2), costAt (odds ((n+3)^2-1) i) (odds ((n+3)^2-1) j) n r)
      ≤ 2200000*(m:ℝ)^4 := by
  have he := combined hn hm hi hj
  have hi' := enough_steps hn hm hi
  have hj' := enough_steps hn hm hj
  rw [show (m:ℝ)^4 = ((m:ℝ)^2)^2 by ring]
  refine square_cost (odds_pos (by omega)) (odds_pos (by omega)) hn ?_ ?_ he
  · exact_mod_cast (show 1 ≤ m^2 from Nat.one_le_iff_ne_zero.mpr (by positivity))
  · have h0 : 4*(m:ℝ)^2 ≤ n+3 := by exact_mod_cast hm
    apply le_of_mul_le_mul_left _ (show 0 < (n+3:ℝ) by positivity)
    linarith only [he,h0]

theorem central (hi : i < l) (hj : j < l) (hp : 0 < m) (hm : i ≤ m^2) (hh : j ≤ m^2) :
    scaleAt (odds l i) (odds l j) ^ l ≤
      (16*(m:ℝ)^2*twin l i j)*(odds l i^i*odds l j^j) := by
  have h1 := odds_pos hi
  have h2 := odds_pos hj
  have h := mul_le_mul (mode_weight hi hp hm) (mode_weight hj hp hh)
    (by positivity) (mul_nonneg (by positivity) (term_nn hi i))
  rw [scaleAt,mul_pow]
  refine h.trans_eq ?_
  unfold term twin
  ring

end
end Theory.KitaevPauli.Ring.QuadraticCounts
