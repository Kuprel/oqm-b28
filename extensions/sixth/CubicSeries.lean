import CubicSignal

/-!
# Testing a zero by the first few derivatives or by the full series
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Cubic
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Boundary Susceptibility Amplified
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

theorem partial_block (ht : 1/8 ≤ t) (hz : bulk t = 0) (n m : ℕ) :
    ∑ i ∈ Finset.range m, (loss t (n+i) / 5) ^ 6 ≤ total t (n+m) - total t n := by
  have p : 0 < t := by linarith
  refine (Finset.sum_le_sum (s := Finset.range m)
    (fun i _ => sixth ht (n+i) (total_bounded p hz _).le)).trans_eq ?_
  simpa only [Nat.add_assoc,Nat.add_zero] using
    (Finset.sum_range_sub (fun i => total t (n+i)) m)

theorem strict_sum (ht : 1/8 ≤ t) (hz : bulk t = 0) (m : ℕ) :
    ∑ i ∈ Finset.range m, (loss t i / 5)^6 < 1/2 - t^2 := by
  have p : 0 < t := by linarith
  have h := partial_block ht hz 0 m
  simp only [Nat.zero_add] at h
  linarith only [h,total_bounded p hz m,square_lower p 0]

theorem positive_from_partial (ht : 1/8 ≤ t) (m : ℕ)
    (h : 1/2 - t^2 ≤ ∑ i ∈ Finset.range m, ((1 - susceptibility t i) / 5)^6) :
    0 < bulk t := by
  have p : 0 < t := by linarith
  simp only [susceptibility_eq,sub_sub_cancel] at h
  exact (Propagation.nonnegative p).lt_of_ne (fun e => h.not_gt (strict_sum ht e.symm m))

theorem sixth_bound (ht : 1/8 ≤ t) (hz : bulk t = 0) :
    ∑' n : ℕ, ((1 - susceptibility t n) / 5)^6 ≤ 1/2 - t^2 := by
  have p : 0 < t := by linarith
  simp only [susceptibility_eq,sub_sub_cancel]
  exact Real.tsum_le_of_sum_range_le
    (fun n => pow_nonneg (div_nonneg (loss_range p n).1 (by norm_num)) _)
    (fun m => (strict_sum ht hz m).le)

theorem zero_iff_sixth (ht : 1/8 ≤ t) :
    bulk t = 0 ↔ Summable (fun n => (1 - susceptibility t n)^6) := by
  have p : 0 < t := by linarith
  simp only [susceptibility_eq,sub_sub_cancel]
  exact ⟨fun hz => series_control p hz (by norm_num : (0:ℝ) < 5)
    (fun n => sixth ht n (total_bounded p hz _).le), zero_of_summable p⟩

noncomputable def power (t : ℝ) := if 1/8 ≤ t then 6 else degree t

theorem power_eq (ht : 1/8 ≤ t) : power t = 6 := by rw [power,ite_eq_left ht]

theorem summable_power (ht : 0 < t) (hz : bulk t = 0) :
    Summable (fun n => loss t n ^ power t) := by
  unfold power
  split
  next h =>
    simpa only [susceptibility_eq,sub_sub_cancel] using (zero_iff_sixth h).mp hz
  exact summable_loss ht hz

end
end Theory.KitaevCut.Cubic
