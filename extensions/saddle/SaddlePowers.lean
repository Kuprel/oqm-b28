import PairDecayIndividual

/-!
# Convergence of bounded powers from a small one-step residual
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Saddle
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {x y w d g M : ℝ} {l : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem iterate_error {A X : Matrix ι ι ℂ}
    (h : ∀ j ≤ k, ‖A^j‖ ≤ M) :
    ‖A^k * X - X‖ ≤ k * (M * ‖A * X - X‖) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hl := ih (fun j hj => h j (hj.trans k.le_succ))
    rw [pow_succ,mul_assoc,show A^k * (A * X) - X =
      A^k * (A * X - X) + (A^k * X - X) by rw [mul_sub];abel]
    apply (norm_add_le _ _).trans
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ (M * _)]
    exact add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (h _ k.le_succ) (norm_nonneg _))) hl

theorem late_error {A X P : Matrix ι ι ℂ} (hm : m ≤ k)
    (h : ∀ j ≤ k, ‖A^j‖ ≤ M) :
    ‖A^k - P‖ ≤ M * ‖A^m - X‖ + (k:ℝ) * (M * ‖A * X - X‖) + ‖X - P‖ := by
  have hM := (norm_nonneg _).trans (h 0 (Nat.zero_le k))
  have hl := iterate_error (A:=A) (X:=X) (k:=k-m)
    (fun j hj => h j (hj.trans (Nat.sub_le k m)))
  have hh : A^k - P =
      A^(k-m) * (A^m - X) + (A^(k-m)*X-X) + (X-P) := by
    rw [mul_sub, ← pow_add,Nat.sub_add_cancel hm]
    abel
  rw [hh]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (h _ (Nat.sub_le _ _)) (norm_nonneg _))) (hl.trans ?_)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)

theorem stable {A X : ℕ → Matrix ι ι ℂ} {Q P : Matrix ι ι ℂ} {L : ℕ → ℕ}
    (hl : Tendsto L atTop atTop)
    (hA : Tendsto A atTop (𝓝 Q)) (hX : Tendsto X atTop (𝓝 P))
    (hp : Tendsto (fun m : ℕ => Q^m) atTop (𝓝 P))
    (hb : ∀ᶠ k in atTop, ∀ j ≤ L k, ‖(A k)^j‖ ≤ M)
    (he : Tendsto (fun k => (L k:ℝ) * ‖A k * X k - X k‖) atTop (𝓝 0)) :
    Tendsto (fun k => (A k)^(L k)) atTop (𝓝 P) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hx : Tendsto (fun m : ℕ => M * ‖Q^m - P‖) atTop (𝓝 0) := by
    simpa using ((hp.sub_const P).norm.const_mul M)
  obtain ⟨m,hm⟩ := (hx.eventually (gt_mem_nhds hε)).exists
  have hi : Tendsto (fun k => M * ‖(A k)^m - X k‖ +
      M*((L k:ℝ) * ‖A k * X k - X k‖) + ‖X k - P‖) atTop (𝓝 (M * ‖Q^m-P‖)) := by
    simpa using (((((hA.pow m).sub hX).norm.const_mul M).add (he.const_mul M)).add
      (hX.sub_const P).norm)
  filter_upwards [hl.eventually (eventually_ge_atTop m),hb,hi.eventually (gt_mem_nhds hm)]
    with k hk hk' hh
  rw [dist_eq_norm]
  rw [mul_left_comm M (L k:ℝ)] at hh
  exact (late_error hk hk' (X:=X k)).trans_lt hh

end
end Theory.KitaevCut.Saddle
