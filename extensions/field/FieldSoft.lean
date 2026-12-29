import FieldSquare

/-! The inequality for the end of an arbitrary prefix. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Window.Field
open Finset SoftLeft
noncomputable section

variable {n c : ℕ} {g : ℝ} {K U : Op}

theorem bound_left (hc : c+1 < n) (ak : Adj n K U)
    (lK : ∀ i ≤ c, Commute K (Lo i)) (lU : ∀ i ≤ c, Commute U (Lo i))
    (jU : ∀ i < c, Commute U (Jo i)) (f : Jo c * K = U * Jo c)
    (φ : ℕ → ℝ) :
    0 ≤ ∑ x ∈ range (2^n), φ x^2 + ∑ k ∈ range (c+1), hh g n k φ + ∑ x ∈ range (2^n), (K φ x)^2 -
      2 * ∑ x ∈ range (2^n), sl x (c+1) * φ x * K φ x := by
  have sy : Adj n (B (sc g) Lo Jo (c+1) + K*S Lo (c+1))
      (B (sc g) Lo Jo (c+1) + U*S Lo (c+1)) := by
    intro v w
    have hS : Commute U (S Lo (c+1)) := comm_S _ fun i hi => lU i (by omega)
    simp only [LinearMap.add_apply, Pi.add_apply, add_mul, mul_add, sum_add_distrib, (B_sy g n _ hc) v w]
    rw [hS.eq]
    change _ + ∑ x ∈ range (2^n), K (S Lo (c+1) v) x * w x =
      _ + ∑ x ∈ range (2^n), v x * S Lo (c+1) (U w) x
    rw [ak, S_sy n (c+1)]
  have p : 0 ≤ ∑ x ∈ range (2^n), φ x * ((B (sc g) Lo Jo (c+1) + U*S Lo (c+1)) *
      (B (sc g) Lo Jo (c+1) + K*S Lo (c+1))) φ x := by
    have v := sy φ ((B (sc g) Lo Jo (c+1) + K*S Lo (c+1)) φ)
    refine le_trans ?_ (le_of_eq v)
    exact sum_nonneg fun x _ => mul_self_nonneg _
  rw [square_left lK lU jU f] at p
  have e : ∀ x, φ x * (1 + ∑ k ∈ range (c+1), h (sc g) Lo Jo k + U*K - (K+U)*Lo c) φ x =
      φ x^2 + ∑ k ∈ range (c+1), φ x * h (sc g) Lo Jo k φ x + φ x * U (K φ) x -
      (φ x * K (Lo c φ) x + φ x * U (Lo c φ) x) := by
    intro x
    have : (1 + ∑ k ∈ range (c+1), h (sc g) Lo Jo k + U*K - (K+U)*Lo c) φ x =
        φ x + ∑ k ∈ range (c+1), h (sc g) Lo Jo k φ x + U (K φ) x -
          (K (Lo c φ) x + U (Lo c φ) x) := by
      rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.add_apply, Pi.sub_apply, Pi.add_apply, Pi.add_apply,
        LinearMap.sum_apply, Finset.sum_apply]
      rfl
    rw [this, mul_sub, mul_add, mul_add, mul_sum]; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum] at p
  have q1 : ∑ x ∈ range (2^n), φ x * ∑ k ∈ range (c+1), h (sc g) Lo Jo k φ x =
      ∑ k ∈ range (c+1), hh g n k φ := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k hk => h_sum (by have := mem_range.1 hk; omega) φ
  have q2 : ∑ x ∈ range (2^n), φ x * U (K φ) x = ∑ x ∈ range (2^n), (K φ x)^2 := by
    rw [← ak]; exact sum_congr rfl fun x _ => (pow_two _).symm
  have q3 : ∑ x ∈ range (2^n), φ x * U (Lo c φ) x =
      ∑ x ∈ range (2^n), sl x (c+1) * φ x * K φ x := by
    rw [← ak]
    exact sum_congr rfl fun x _ => by rw [sl, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Lo_apply, Nat.add_sub_cancel]; ring
  have q4 : ∑ x ∈ range (2^n), φ x * K (Lo c φ) x =
      ∑ x ∈ range (2^n), sl x (c+1) * φ x * K φ x := by
    have t : K (Lo c φ) = Lo c (K φ) := DFunLike.congr_fun (lK c le_rfl).eq φ
    rw [t]
    exact sum_congr rfl fun x _ => by rw [sl, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Lo_apply, Nat.add_sub_cancel]; ring
  rw [q1, q2, q3, q4, ← two_mul] at p
  exact p

end
end Theory.KitaevCut.Window.Field
