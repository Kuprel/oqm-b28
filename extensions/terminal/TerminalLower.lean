import TerminalWeights

/-!
# A lower bound for each coefficient by testing against positive weights
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevPauli.Ring.Terminal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem Good.stamp {u : Config n → ℝ} (h : Good u) (i : Fin (n+3))
    (hd : 0 < d) (hd' : d^2 ≤ 3) :
    Good (fun w => stamp i u w / d) := by
  refine ⟨fun w => div_pos (h.stamp_pos i w) hd,?_⟩
  have hd2 : 2*Real.log d ≤ Real.log 3 := by
    simpa using Real.log_le_log (pow_pos hd 2) hd'
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun _ : Config n => fun _ => hd2
  rw [← Finset.mul_sum] at hsum
  simp_rw [fun w => Real.log_div (h.stamp_pos i w).ne' hd.ne']
  rw [Finset.sum_sub_distrib]
  linarith only [hsum,h.gain i]

theorem weighted (n k j : ℕ) (hd : 0 < d) (hd' : d^2 ≤ 3)
    {u : Config n → ℝ} (h : Good u) :
    (Fintype.card (Config n):ℝ) * scale n k j d ≤ ∑ w, u w * entry n k j w := by
  induction k generalizing u j with
  | zero =>
    cases j with
    | zero => simpa [entry_initial,scale] using h.total
    | succ j => simp [entry_zero,scale]
  | succ k ih =>
    cases j with
    | zero =>
      simp only [entry_initial,scale,Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one,
        ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right h.total (by positivity)
    | succ j =>
      rw [scale_succ,Finset.mul_sum]
      simp_rw [entry_succ,Finset.mul_sum]
      rw [Finset.sum_comm (f := fun w i => u w *
        (plain i (entry n k (j+1)) w + stamp i (entry n k j) w))]
      apply Finset.sum_le_sum
      intro i _
      simp only [mul_add,Finset.sum_add_distrib]
      rw [plain_dual,stamp_dual]
      apply add_le_add (ih (j+1) (h.plain i))
      have hs := ih j (h.stamp i hd hd')
      have e (w : Config n) :
          (stamp i u w / d) * entry n k j w = stamp i u w * entry n k j w / d := by ring
      simp_rw [e] at hs
      rw [← Finset.sum_div,le_div_iff₀ hd] at hs
      convert hs using 1
      ring

theorem lower (n k j : ℕ) (hd : 0 < d) (hd' : d^2 ≤ 3) :
    (Fintype.card (Config n):ℝ) * scale n k j d ≤ (count n k j:ℝ) := by
  simpa only [one_mul,entry_sum] using weighted n k j hd hd' (good_one n)

end
end Theory.KitaevPauli.Ring.Terminal
