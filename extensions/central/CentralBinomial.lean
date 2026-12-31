import PathGapEnergy

/-!
# Mode and normalization of a binomial row
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Central
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def prob (k j : ℕ) (x : ℝ) : ℝ := (k.choose j:ℝ) * profile j (k-j) x

def Mode (k j : ℕ) (x : ℝ) : Prop :=
  j ≤ k ∧ (j:ℝ) ≤ (k+1:ℝ)*x ∧ (k+1:ℝ)*x ≤ j+1

theorem prob_nonneg (hx : x ∈ Icc (0:ℝ) 1) (k j : ℕ) : 0 ≤ prob k j x :=
  mul_nonneg (by positivity) (profile_nonneg _ _ hx)

theorem prob_sum (k : ℕ) (x : ℝ) : ∑ j ∈ Finset.range (k+1), prob k j x = 1 := by
  have h := add_pow x (1-x) k
  rw [add_sub_cancel,one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  unfold prob profile
  ring

theorem prob_le (hx : x ∈ Icc (0:ℝ) 1) (hj : j ≤ k) : prob k j x ≤ 1 := by
  have h := Finset.single_le_sum (f := fun i => prob k i x) (fun i _ => prob_nonneg hx k i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  rwa [prob_sum] at h

theorem prob_step (x : ℝ) (hj : j < k) :
    (j+1:ℝ)*(1-x)*prob k (j+1) x = ((k:ℝ)-j)*x*prob k j x := by
  have hc : (k.choose (j+1):ℝ) * (j+1:ℝ) = k.choose j * ((k:ℝ)-j) := by
    rw [← Nat.cast_sub hj.le]
    exact_mod_cast Nat.choose_succ_right_eq k j
  have he : (1-x)^(k-j) = (1-x)^(k-(j+1)) * (1-x) := by
    rw [← pow_succ, show k-(j+1)+1 = k-j by omega]
  rw [prob,prob,profile,profile,he,pow_succ x]
  linear_combination x^j*x*(1-x)^(k-(j+1))*(1-x)*hc

theorem prob_up (hx : x ∈ Ico (0:ℝ) 1) (hj : j < k)
    (h : (j+1:ℝ) ≤ (k+1:ℝ)*x) : prob k j x ≤ prob k (j+1) x := by
  apply le_of_mul_le_mul_left _ (mul_pos (by positivity : 0 < (j+1:ℝ)) (sub_pos.mpr hx.2))
  rw [prob_step x hj]
  exact mul_le_mul_of_nonneg_right (by linarith) (prob_nonneg ⟨hx.1,hx.2.le⟩ _ _)

theorem prob_down (hx : x ∈ Ico (0:ℝ) 1) (hj : j < k)
    (h : (k+1:ℝ)*x ≤ j+1) : prob k (j+1) x ≤ prob k j x := by
  apply le_of_mul_le_mul_left _ (mul_pos (by positivity : 0 < (j+1:ℝ)) (sub_pos.mpr hx.2))
  rw [prob_step x hj]
  exact mul_le_mul_of_nonneg_right (by linarith) (prob_nonneg ⟨hx.1,hx.2.le⟩ _ _)

theorem Mode.top (h : Mode k j x) (hx : x ∈ Ico (0:ℝ) 1) (hi : i ≤ k) :
    prob k i x ≤ prob k j x := by
  rcases le_total i j with hl|hr
  · have e := h.2.1
    have hj := h.1
    clear h
    induction j,hl using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      rw [Nat.cast_add_one] at e
      exact (ih (by linarith) (by omega)).trans (prob_up hx (by omega) e)
  induction i,hr using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi' ih =>
    have hl : (j:ℝ) ≤ i := by exact_mod_cast hi'
    exact (prob_down hx (by omega) (by linarith [h.2.2])).trans (ih (by omega))

theorem Mode.lower (h : Mode k j x) (hx : x ∈ Ico (0:ℝ) 1) :
    1 ≤ (k+1:ℝ)*prob k j x := by
  have he : ∑ i ∈ Finset.range (k+1), prob k i x ≤
      ∑ _ ∈ Finset.range (k+1), prob k j x :=
    Finset.sum_le_sum fun i hi => h.top hx (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  simpa only [prob_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add_one] using he

end
end Theory.KitaevPauli.Ring.Central
