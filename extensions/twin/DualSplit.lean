import LiftCut
import CreditWeights

/-! The two noise estimates pay for separate coordinates in the splitting identity. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Form
open Finset
noncomputable section
variable {X K : Type} [Fintype X] [Fintype K] (F : Form X K)

/-- The additional term is a quadratic form on each restricted vector. -/
def Paid {n : ℕ} (A : Fin n → X → ℝ) (D : Fin n → (X → ℝ) → ℝ) (κ : X → ℝ) (C : ℝ) : Prop :=
  ∀ ψ : X → ℝ, (∀ x, 0 ≤ ψ x) →
    F.N (fun k x => ∑ i, |A i x - A i (F.σ k x)|) ψ ≤
      ∑ x, κ x * ψ x ^ 2 + C * F.E ψ + ∑ i, D i (fun x => A i x * ψ x)

/-- The same vector must occur in the two quadratic forms. -/
theorem paid_cut {n b : ℕ} {C δ : ℝ} {κ κ₁ V : X → ℝ} {D : Fin n → (X → ℝ) → ℝ} (W : CreditWeights n b C)
    (hC : 0 ≤ C) (hd : 0 ≤ δ) (pos : ∀ ψ, 0 ≤ F.E ψ)
    {A : Fin n → X → ℝ} (bit : ∀ i x, A i x = 0 ∨ A i x = 1)
    {m : X → ℕ} (size : ∀ x, m x ≤ n) (count : ∀ x, ∑ i, A i x = m x)
    (matchW : ∀ i ≤ n, W.g i = W.u i)
    (cut : ∀ i : Fin n, ∀ ψ : X → ℝ, (∀ x, 0 ≤ ψ x) → (∀ x, A i x = 0 → ψ x = 0) →
      ∑ x, (V x - δ * (n - ((i:ℕ)+1))) * ψ x ^ 2 + D i ψ ≤ F.E ψ)
    (noise : F.Noise (fun k x => ∑ i, |A i x - A i (F.σ k x)|) κ C)
    (noise₁ : F.Paid A D κ₁ C)
    (few : ∀ k x, ∑ i, |A i x - A i (F.σ k x)| ≤ b) :
    F.Low fun x => m x * W.u (m x)^2 * (V x - δ*(n - ((m x:ℝ)+1)/2)) - κ₁ x * W.g (m x)^2 - κ x * W.t (m x)^2 := by
  intro ψ hψ
  let g := fun x => W.g (m x)
  let t := fun x => W.t (m x)
  have hg : ∀ x, 0 ≤ g x * ψ x := fun x => mul_nonneg (W.g0 _ (size x)) (hψ x)
  have ht : ∀ x, 0 ≤ t x * ψ x := fun x => mul_nonneg (W.t0 _ (size x)) (hψ x)
  let R := fun k x => ∑ i, |A i x - A i (F.σ k x)|
  have ch : ∀ k x, F.dist (W.weights m A) k x ≤
      g x * g (F.σ k x) * R k x + t x * t (F.σ k x) * R k x := by
    intro k x
    rw [← add_mul]
    exact W.change hC bit size count (few k x)
  have nd := F.N_mono ch hψ
  rw [N_add, N_move, N_move] at nd
  have bound := nd.trans (add_le_add (noise₁ _ hg) (noise _ ht))
  have eq := F.split (W.weights m A) 1 (W.norm hC bit size count) ψ
  simp only [Fintype.sum_option, CreditWeights.weights, Option.elim, one_pow, one_mul] at eq
  have sc : F.E (fun x => √C * W.g (m x) * ψ x) = C * F.E (fun x => g x * ψ x) := by
    simp only [mul_assoc, g]
    rw [scaled_energy, Real.sq_sqrt hC]
  have sc' : F.E (fun x => √C * W.t (m x) * ψ x) = C * F.E (fun x => t x * ψ x) := by
    simp only [mul_assoc, t]
    rw [scaled_energy, Real.sq_sqrt hC]
  rw [sc, sc'] at eq
  have pieces := sum_le_sum (s := univ) fun i _ => cut i (fun x => W.u (m x)*A i x*ψ x)
    (fun x => mul_nonneg (mul_nonneg (W.nonneg _ (size x))
      (by rcases bit i x with h | h <;> simp [h])) (hψ x)) (fun x h => by simp [h])
  have same : ∀ i, D i (fun x => W.u (m x) * A i x * ψ x) = D i (fun x => A i x * (g x * ψ x)) := by
    intro i
    congr 1
    funext x
    dsimp only [g]
    rw [matchW _ (size x)]
    ring
  rw [sum_add_distrib, sum_comm] at pieces
  simp only [same] at pieces
  have avg : ∑ x, (m x * W.u (m x)^2 * (V x - δ*(n - ((m x:ℝ)+1)/2))) * ψ x^2 ≤
      ∑ x, ∑ i : Fin n, (V x - δ * (n - ((i:ℕ)+1))) * (W.u (m x)*A i x*ψ x)^2 := by
    refine sum_le_sum fun x _ => ?_
    have p := (positions n (fun i => A i x) (fun i => bit i x)).1
    rw [count x] at p
    have ex : ∑ i : Fin n, (V x - δ * (n - ((i:ℕ)+1))) * (W.u (m x)*A i x*ψ x)^2 =
        ((V x - δ*n) * (m x:ℝ) + δ * ∑ i, A i x * ((i:ℕ)+1)) * (W.u (m x)*ψ x)^2 := by
      rw [← count, mul_sum, mul_sum, ← sum_add_distrib, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rcases bit i x with a | a <;> rw [a] <;> ring
    rw [ex]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p hd)
      (sq_nonneg (W.u (m x)*ψ x))]
  have total := le_trans (add_le_add_left avg _) pieces
  have neg := pos (fun x => W.r (m x) * ψ x)
  simp only [sub_mul, sum_sub_distrib]
  simp only [mul_pow, ← mul_assoc] at bound total
  dsimp [g, t] at bound eq total
  linarith only [total, neg, bound, eq]

end
end Theory.KitaevCut.Form
