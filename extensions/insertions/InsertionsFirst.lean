import InsertionsVisits

/-! Bound the norm of the weighted visit vector and count returns with at least one mark. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Insertions
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}

theorem cross (x y : Config n → ℝ) : 2*(x ⬝ᵥ y) ≤ x ⬝ᵥ x + y ⬝ᵥ y := by
  have h := norm_nn (x-y)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm y x] at h
  linarith

theorem norm_compare (hs : 0 ≤ s) (hk : 12*k*s ≤ 1) (n : ℕ) :
    visits s n k ⬝ᵥ visits s n k ≤ 2 * (visits 0 n k ⬝ᵥ visits 0 n k) := by
  let x := visits s n k
  let y := visits 0 n k
  have ha : x ⬝ᵥ (x-y) ≤ x ⬝ᵥ first s n k *ᵥ x :=
    dotProduct_le_dotProduct_of_nonneg_left (compare hs n k) (visits_nn hs n k)
  rw [dotProduct_sub] at ha
  have hb := form_bound (pos_first hs n k) (rows_first hs n k) (cols_first hs n k) x x
  change x ⬝ᵥ x ≤ 2*(y ⬝ᵥ y)
  linarith only [ha,hb,cross x y,mul_le_mul_of_nonneg_right hk (norm_nn x)]

theorem mixed (hs : 0 ≤ s) (hk : 12*k*s ≤ 1) (n : ℕ) :
    singles n ⬝ᵥ (visits s n k - visits 0 n k) ≤
    (9/2)*s*(visits 0 n k ⬝ᵥ visits 0 n k) := by
  apply le_trans (dotProduct_le_dotProduct_of_nonneg_left (compare hs n k) (nonneg_singles n))
  rw [first_dot]
  have hr := row_marks hs n
  have hc : rows (marks s n)ᵀ (3*s) := by rw [sym_marks];exact hr
  have hf := form_bound (pos_marks hs n) hr hc (visits 0 n k) (visits s n k)
  linarith only [hf,mul_le_mul_of_nonneg_left (norm_compare hs hk n) hs]

theorem mixed_window (hs : 0 ≤ s) (hk : 12*k*s ≤ 1) (hn : 256 ≤ n) (ht : k ≤ (n+3)^2) :
    singles n ⬝ᵥ (visits s n k - visits 0 n k) ≤ 18005*s*(n+3:ℝ)^3 := by
  have h := mul_le_mul_of_nonneg_left (Escape.square_bound hn ht) hs
  have h0 : 0 ≤ s*(n+3:ℝ)^3 := by positivity
  linarith only [h,h0,mixed hs hk n]

end
end Theory.KitaevPauli.Ring.Insertions
