import ZoneSlope

set_option autoImplicit false
namespace Theory.KitaevCut.Zone
noncomputable section
open Finset
variable {X K : Type} [Fintype X] [Fintype K] (F : Form X K)

/-- Inserting a weight in a noise inequality. -/
theorem weighted {f o i ψ : X → ℝ} {D b : ℝ} (b0 : 0 ≤ b) (pos : ∀ ψ, 0 ≤ F.E ψ)
    (hψ : ∀ x, 0 ≤ ψ x) (f0 : ∀ x, 0 ≤ f x) (fb : ∀ x, f x ^ 2 ≤ b)
    (df : ∀ k x, (f x - f (F.σ k x))^2 ≤ 1 / (16*D^2) * (F.var i k x + F.var o k x)) :
    F.E (fun x => f x * ψ x) ≤ 2*b * F.E ψ + 1 / (8*D^2) * (F.N (F.var i) ψ + F.N (F.var o) ψ) := by
  let s : Fin 2 → X → ℝ := ![f, fun x => Real.sqrt (2*b-f x^2)]
  have e : (Real.sqrt (2*b))^2 = 2*b := Real.sq_sqrt (by positivity)
  have norm : ∀ x, ∑ c, s c x ^ 2 = (Real.sqrt (2*b)) ^ 2 := by
    intro x
    simp only [s, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e]
    rw [Real.sq_sqrt (by linarith [fb x])]
    ring
  have a := F.one_le s _ norm pos 0 ψ
  rw [e] at a
  have n := F.N_mono (m := F.dist s)
    (m' := fun k x => 1 / (8*D^2) * (F.var i k x + F.var o k x)) (by
      intro k x
      simp only [s, Form.dist, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h := compl (f0 x) (f0 (F.σ k x)) (fb x) (fb (F.σ k x))
      rw [show 1 / (8*D^2) = 2*(1 / (16*D^2)) by ring]
      linarith [df k x]) hψ
  rw [F.N_smul, F.N_add] at n
  exact a.trans (add_le_add_right n _)

def loss (γ D : ℝ) : ℝ := γ/(4*D^2)
def rate (γ D : ℝ) : ℝ := γ * (5/2 + 2 * loss γ D)

theorem localized {f g i o κi κo : X → ℝ} {D γ : ℝ}
    (pos : ∀ ψ, 0 ≤ F.E ψ) (γ0 : 0 ≤ γ)
    (hi : F.Noise (F.var i) κi γ) (ho : F.Noise (F.var o) κo γ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1/2)
    (df : ∀ k x, (f x - f (F.σ k x))^2 ≤ 1 / (16*D^2) * (F.var i k x + F.var o k x))
    (dg : ∀ k x, (g x - g (F.σ k x))^2 ≤ 1 / (16*D^2) * (F.var i k x + F.var o k x)) :
    F.Noise (fun k x => f x * f (F.σ k x) * F.var i k x + g x * g (F.σ k x) * F.var o k x)
      (fun x => (f x^2 + loss γ D) * κi x + (g x^2 + loss γ D) * κo x) (rate γ D) := by
  intro ψ hψ
  have a := weighted F (b := 1) (by norm_num) pos hψ (fun x => (hf x).1)
    (fun x => by nlinarith [hf x]) df
  have c := weighted F (b := 1/4) (by norm_num) pos hψ (fun x => (hg x).1)
    (fun x => by nlinarith [hg x]) dg
  have pi := hi (fun x => f x * ψ x) fun x => mul_nonneg (hf x).1 (hψ x)
  have po := ho (fun x => g x * ψ x) fun x => mul_nonneg (hg x).1 (hψ x)
  have z0 : 0 ≤ loss γ D := by unfold loss; positivity
  have add := mul_le_mul_of_nonneg_left (add_le_add (hi ψ hψ) (ho ψ hψ)) z0
  have prod := mul_le_mul_of_nonneg_left (add_le_add a c) γ0
  have s : ∑ x, ((f x^2 + loss γ D) * κi x + (g x^2 + loss γ D) * κo x) * ψ x^2 =
      ∑ x, κi x * (f x * ψ x)^2 + ∑ x, κo x * (g x * ψ x)^2 +
        loss γ D * ((∑ x, κi x * ψ x^2) + ∑ x, κo x * ψ x^2) := by
    simp only [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [F.N_add, F.N_move, F.N_move, s]
  unfold rate loss at *
  linear_combination pi + po + prod + add

end
end Theory.KitaevCut.Zone
