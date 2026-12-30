import InsetJointWeights

/-!
# Total weights for the mixed and diagonal estimates
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator
noncomputable section

variable {z d r s t : ℝ}

def share (s t : ℝ) (p : Pair) :=
  (s ^ p.1.length * t ^ p.2.length)^2 * weight (width p)

theorem share_pos {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (p : Pair) :
    0 < share s t p :=
  mul_pos (sq_pos_of_pos (by positivity)) (weight_pos _)

theorem mixed_left (w : Word) (hz : ratio ≤ z) (hz1 : z < 1)
    (hd : 1 ≤ d^2 * (1-z^2)) :
    ∑ p ∈ eligible w, share z 1 p ≤ d^2 := by
  apply le_trans _ ((pack_left w hz hz1.le).trans (bounded_geom _ hz hz1 hd))
  apply le_of_eq
  simp only [share, one_pow, mul_one, ← pow_mul]
  exact sum_congr rfl fun p _ => by rw [Nat.mul_comm]

theorem mixed_right (w : Word) (hz : ratio ≤ z) (hz1 : z < 1)
    (hd : 1 ≤ d^2 * (1-z^2)) :
    ∑ p ∈ eligible w, share 1 z p ≤ d^2 := by
  apply le_trans _ ((pack_right w hz hz1.le).trans (bounded_geom _ hz hz1 hd))
  apply le_of_eq
  simp only [share, one_pow, one_mul, ← pow_mul]
  exact sum_congr rfl fun p _ => by rw [Nat.mul_comm]

theorem diagonal (w : Word) (hz : ratio ≤ z) (hz1 : z < 1)
    (hd : 1 ≤ d^2 * (1-z^2)) :
    ∑ p ∈ eligible w, share z z p ≤ (0.613*d)^2 := by
  cases w with
  | nil =>
    have h : eligible [] = ∅ := by simp [eligible, cuts]
    rw [h, sum_empty]
    exact sq_nonneg _
  | cons i w =>
    have h := packed_count (i :: w)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
    have h0 : ∑ p ∈ eligible (i :: w), weight (width p) ≤ ↑w.length + 2 := by linarith
    apply le_trans _ ((mul_le_mul_of_nonneg_right h0 (pow_nonneg (sq_nonneg z) w.length)).trans
      (length_estimate w.length hz hz1 hd))
    rw [Finset.sum_mul]
    refine sum_le_sum fun p hp => le_of_eq ?_
    have he := lengths hp
    rw [List.length_cons] at he
    rw [share, ← pow_add, show p.1.length+p.2.length = w.length by omega,
      ← pow_mul, ← pow_mul, Nat.mul_comm]
    ring
def Admits (r s t d : ℝ) : Prop :=
  ∀ w, ∑ p ∈ eligible w, share (r/s) (r/t) p ≤ d^2

theorem admits_ratio (hr : 1.01175 ≤ r) (hrt : r < t) (hz : ratio ≤ r/t)
    (hb : t^2 ≤ d^2*(t^2-r^2)) :
    Admits r t r d ∧ Admits r r t d ∧ Admits r t t (0.613*d) := by
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := hr0.trans hrt
  have hz1 := (div_lt_one ht0).mpr hrt
  have hd : 1 ≤ d^2*(1-(r/t)^2) := by
    rw [div_pow]
    field_simp
    linarith
  exact ⟨fun w => by rw [div_self hr0.ne']; exact mixed_left w hz hz1 hd,
    fun w => by rw [div_self hr0.ne']; exact mixed_right w hz hz1 hd,
    fun w => diagonal w hz hz1 hd⟩

theorem admits (hr : 1.01175 ≤ r) (hrt : r < t) (ht : t ≤ 1.0125)
    (hb : t^2 ≤ d^2*(t^2-r^2)) :
    Admits r t r d ∧ Admits r r t d ∧ Admits r t t (0.613*d) := by
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := hr0.trans hrt
  have hz : ratio ≤ r/t := by
    unfold ratio
    exact div_le_div₀ hr0.le hr ht0 ht
  exact admits_ratio hr hrt hz hb

end
end Theory.KitaevCut.Inset.Joint
