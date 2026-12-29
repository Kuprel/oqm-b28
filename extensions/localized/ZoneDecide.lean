import ZoneCurve
import ZoneNoise

set_option autoImplicit false
namespace Theory.KitaevCut.Zone
noncomputable section
open Finset

variable {X K : Type} [Fintype X] [Fintype K] (F : Form X K)

/-- Cost from each coordinate of a gate. -/
def price (γ A D m k j : ℝ) : ℝ :=
  (inner A D m ^ 2 + loss γ D) * k + (outer A D m ^ 2 + loss γ D) * j

theorem decide_noise {o i κo κi : X → ℝ} {γ w D A : ℝ}
    (pos : ∀ ψ, 0 ≤ F.E ψ) (γ0 : 0 ≤ γ) (hw : 0 < w) (hD : 0 < D)
    (hd : ∀ k x, o x = o (F.σ k x) ∨ i x = i (F.σ k x))
    (hm : ∀ k x, |(o x+i x)/2 - (o (F.σ k x)+i (F.σ k x))/2| ≤ A)
    (ho : F.Noise (F.var o) κo γ) (hi : F.Noise (F.var i) κi γ) :
    F.Noise (F.chd (fun x => sn (clip (Tail.crd (o x) (i x) / w))) fun x => cs (clip (Tail.crd (o x) (i x) / w)))
      (fun x => 0.6226/w^2 * price γ A D ((o x+i x)/2) (κi x) (κo x))
      (0.6226/w^2 * rate γ D) := by
  let m := fun x => (o x + i x)/2
  let f := fun x => inner A D (m x)
  let g := fun x => outer A D (m x)
  have dm : ∀ k x, (m x - m (F.σ k x))^2 = (F.var i k x + F.var o k x)/4 := by
    intro k x
    simp only [m, Form.var]
    rcases hd k x with h | h <;> rw [h] <;> ring
  have df : ∀ k x, (f x - f (F.σ k x))^2 ≤ 1 / (16*D^2) * (F.var i k x + F.var o k x) := by
    intro k x
    have h := rlip hD A (m x) (m (F.σ k x))
    rw [dm] at h
    unfold f inner
    linear_combination h / 4
  have dg : ∀ k x, (g x - g (F.σ k x))^2 ≤ 1 / (16*D^2) * (F.var i k x + F.var o k x) := by
    intro k x
    have h := rlip hD A (-(m x)) (-(m (F.σ k x)))
    rw [show (-m x - -m (F.σ k x))^2 = (m x - m (F.σ k x))^2 by ring, dm] at h
    unfold g outer
    linear_combination h / 4
  have hm' := localized F pos γ0 hi ho
    (fun x => ⟨le_trans (by norm_num) (irange _ _ _).1,(irange _ _ _).2⟩)
    (fun x => orange _ _ _) df dg
  intro ψ hψ
  have e := F.N_mono (m := F.chd (fun x => sn (clip (Tail.crd (o x) (i x) / w)))
      fun x => cs (clip (Tail.crd (o x) (i x) / w)))
    (m' := fun k x => 0.6226/w^2 *
      (f x * f (F.σ k x) * F.var i k x + g x * g (F.σ k x) * F.var o k x)) (by
      intro k x
      have c := cost hD (hd k x) (hm k x)
      have l := clip_lip (Tail.crd (o x) (i x) / w) (Tail.crd (o (F.σ k x)) (i (F.σ k x)) / w)
      rw [← sub_div, div_pow] at l
      refine (chord _ _).trans ?_
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (l.trans (div_le_div_of_nonneg_right c (by positivity))) (by norm_num)) hψ
  rw [F.N_smul] at e
  refine e.trans ((mul_le_mul_of_nonneg_left (hm' ψ hψ) (by positivity)).trans (le_of_eq ?_))
  rw [mul_add, mul_sum, mul_assoc _ (rate γ D)]
  congr 1
  exact sum_congr rfl fun x _ => (mul_assoc _ _ _).symm

end
end Theory.KitaevCut.Zone
