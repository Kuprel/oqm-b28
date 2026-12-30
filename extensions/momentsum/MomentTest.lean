import MomentPower

/-!
# A scalar test for the bulk zero set
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.InverseMoment
open Splice Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}
variable {a b x y z k p : ℝ}

def total (A : Mat n) (m : ℕ) : ℝ :=
  ∑ i : Cube n, q (A.adjugate ^ m) (Pi.single i 1)

def obstruction (t : ℝ) (n : ℕ) : ℝ :=
  2^n * ((arm t n).det^2)^(n+1) - total (arm t n) (n+1)

theorem total_lower {A : Mat n} {u : Cube n → ℝ} (ha : Aᵀ = A) (hu : Good A u s)
    (m : ℕ) : (A.det^2)^m ≤ (s^2)^m * total A m := by
  have hh := Finset.sum_le_sum (s := Finset.univ)
    fun (i : Cube n) _ => lower_power ha hu (Pi.single i 1) m
  simp only [dotProduct_single_one,← Finset.mul_sum] at hh
  have hv : ∑ i, u i ^ 2 = 1 := by simp only [pow_two]; exact hu.unit
  rw [hv,mul_one] at hh
  exact hh

theorem total_upper {A : Mat n} {u : Cube n → ℝ} (hu : Good A u s) (m : ℕ) :
    (s^2)^m * total A m ≤ 2^n * (A.det^2)^m := by
  have hh := Finset.sum_le_sum (s := Finset.univ)
    fun (i : Cube n) _ => upper_power hu (Pi.single i 1) m
  simpa only [total,← Finset.mul_sum,dotProduct_single_one,Pi.single_eq_same,
    Finset.sum_const,Finset.card_univ,card_cube,nsmul_eq_mul,mul_one,one_mul,Nat.cast_pow,
    Nat.cast_ofNat,mul_comm] using hh

theorem test_of_small (ht : 0 < t) {u : Cube n → ℝ} (hu : Good (arm t n) u s)
    (ha : s^2 < 1/2) : obstruction t n < 0 := by
  obtain ⟨_,hs⟩ := has_site ht n
  have hp := ht.trans_le (signed_lower ht hu)
  have hd := sq_pos_of_ne_zero (regular ht n)
  have h₁ : (s^2)^(n+1)*2^n < 1 := by
    have hh := pow_lt_pow_left₀ ha (sq_nonneg _) (Nat.succ_ne_zero n)
    have hh' := mul_lt_mul_of_pos_right hh (show (0:ℝ) < 2^n by positivity)
    apply lt_trans hh'
    rw [pow_succ,one_div,inv_pow]
    field_simp
    norm_num
  rw [obstruction,sub_neg]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (s^2)^(n+1) by positivity)
  apply lt_of_lt_of_le _ (total_lower hs.dsym hu (n+1))
  rw [← mul_assoc]
  exact mul_lt_of_lt_one_left (by positivity) h₁

theorem test_of_zero (ht : 0 < t) (hz : bulk t = 0) (n : ℕ) :
    obstruction t n < 0 := by
  obtain ⟨u,s,hu⟩ := exists_arm ht n
  exact test_of_small ht hu (strict ht hz hu)

theorem test_of_large (ht : 0 < t) {u : Cube n → ℝ} (hu : Good (arm t n) u s)
    (hs : 1 < s) : 0 < obstruction t n := by
  have hd := sq_pos_of_ne_zero (regular ht n)
  have h : 1 < (s^2)^(n+1) := one_lt_pow₀ (one_lt_pow₀ hs (by decide : 2 ≠ 0))
    (Nat.succ_ne_zero _)
  have hh := total_upper hu (n+1)
  rw [obstruction,sub_pos]
  apply lt_of_mul_lt_mul_left _ ((zero_lt_one.trans h).le)
  exact hh.trans_lt (lt_mul_of_one_lt_left (by positivity) h)

theorem test_eventual (ht : 0 < t) (hh : 0 < bulk t) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < obstruction t n := by
  obtain ⟨N,hN⟩ := positive_growth ht hh (1/t)
  refine ⟨N,fun j hj => ?_⟩
  obtain ⟨u,s,hu⟩ := exists_arm ht j
  apply test_of_large ht hu
  rw [ratio ht hu]
  linarith only [ht,(div_lt_iff₀ ht).mp (hN j hj u s hu)]

theorem obstruction_iff (ht : 0 < t) :
    0 < bulk t ↔ ∃ n, 0 ≤ obstruction t n := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := test_eventual ht h
    exact ⟨N,(hN N le_rfl).le⟩
  · rintro ⟨n,hn⟩
    have ha : 1/(2+t) ∈ Icc (0:ℝ) (1/2) :=
      ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 2+t)).mpr (by linarith)⟩
    exact lt_of_le_of_ne (density_nonneg ha) fun he =>
      (test_of_zero ht he.symm n).not_ge hn

end
end Theory.KitaevCut.InverseMoment
