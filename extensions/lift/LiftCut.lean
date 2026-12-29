import LiftBase

/-! The second coordinate in the split pays the energy cost of the noise certificate. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Form
open Finset
noncomputable section
variable {X K : Type} [Fintype X] [Fintype K] (F : Form X K)

theorem scaled_energy (t : ℝ) (ψ : X → ℝ) :
    F.E (fun x => t * ψ x) = t^2 * F.E ψ := by
  rw [E, E, mul_sub, mul_sum, mul_sum]
  congr 1
  · exact sum_congr rfl fun x _ => by ring
  · refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring

theorem lifted_cut {n b : ℕ} {C δ : ℝ} {κ V : X → ℝ} (W : CutWeights n b C)
    (hC : 0 ≤ C) (hd : 0 ≤ δ) (pos : ∀ ψ, 0 ≤ F.E ψ)
    {A : Fin n → X → ℝ} (bit : ∀ i x, A i x = 0 ∨ A i x = 1)
    {m : X → ℕ} (size : ∀ x, m x ≤ n) (count : ∀ x, ∑ i, A i x = m x)
    (cut : ∀ i, ∀ ψ : X → ℝ, (∀ x, 0 ≤ ψ x) → (∀ x, A i x = 0 → ψ x = 0) →
      ∑ x, (V x - δ * (n - ((i:ℕ)+1))) * ψ x ^ 2 ≤ F.E ψ)
    (noise : F.Noise (fun k x => ∑ i, |A i x - A i (F.σ k x)|) κ C)
    (few : ∀ k x, ∑ i, |A i x - A i (F.σ k x)| ≤ b) :
    F.Low fun x => m x * W.u (m x)^2 * (V x - δ*(n - ((m x:ℝ)+1)/2)) - κ x * W.g (m x)^2 := by
  intro ψ hψ
  let g := fun x => W.g (m x)
  have hg : ∀ x, 0 ≤ g x * ψ x :=
    fun x => mul_nonneg ((W.nonneg _ (size x)).trans (W.major _ (size x))) (hψ x)
  have ch : ∀ k x, F.dist (W.weights m A) k x ≤
      g x * g (F.σ k x) * ∑ i, |A i x - A i (F.σ k x)| :=
    fun k x => W.change hC bit size count (few k x)
  have nd := F.N_mono ch hψ
  rw [N_move] at nd
  have bound := nd.trans (noise _ hg)
  have eq := F.split (W.weights m A) 1 (W.norm hC bit size count) ψ
  simp only [Fintype.sum_option, CutWeights.weights, Option.elim, one_pow, one_mul] at eq
  have sc : F.E (fun x => √C * W.g (m x) * ψ x) = C * F.E (fun x => g x * ψ x) := by
    simp only [mul_assoc, g]
    rw [scaled_energy, Real.sq_sqrt hC]
  rw [sc] at eq
  have pieces := sum_le_sum (s := univ) fun i _ => cut i (fun x => W.u (m x)*A i x*ψ x)
    (fun x => mul_nonneg (mul_nonneg (W.nonneg _ (size x))
      (by rcases bit i x with h | h <;> simp [h])) (hψ x)) (fun x h => by simp [h])
  rw [sum_comm] at pieces
  have avg : ∑ x, m x * W.u (m x)^2 * (V x - δ*(n - ((m x:ℝ)+1)/2)) * ψ x^2 ≤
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
  have total := avg.trans pieces
  have neg := pos (fun x => W.r (m x) * ψ x)
  simp only [sub_mul, sum_sub_distrib]
  simp only [mul_pow, ← mul_assoc] at bound

  dsimp [g] at bound eq
  linarith only [total, neg, bound, eq]

end
end Theory.KitaevCut.Form
