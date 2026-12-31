import AccumPowers

/-!
# Linear factors vanish against the decaying part of the walk
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Accum
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Vec n} {P J : Mat n}

theorem product_bound {f g : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hstep : ∀ i j, f (i+j) ≤ f i * g j) (hg : Tendsto g atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, (k:ℝ) * f k ≤ C := by
  obtain ⟨m,hm,hs⟩ := ((eventually_gt_atTop 0).and
    (hg.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))).exists
  let C := ∑ k ∈ range (2*m), (k:ℝ)*f k
  have hc (i : ℕ) : 0 ≤ (i:ℝ)*f i := mul_nonneg (Nat.cast_nonneg _) (hf _)
  refine ⟨C,Finset.sum_nonneg (fun i _ => hc i),?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k < 2*m
    · exact single_le_sum (s:=range (2*m)) (f:=fun i : ℕ => (i:ℝ)*f i) (fun i _ => hc i) (mem_range.mpr h)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
    have h1 : ((m+i:ℕ):ℝ) ≤ 2*(i:ℝ) := by exact_mod_cast (show m+i ≤ 2*i by omega)
    have h2 := (hstep i m).trans (mul_le_mul_of_nonneg_left hs.le (hf i))
    rw [add_comm i] at h2
    calc
      _ ≤ (2*(i:ℝ)) * (f i * (1/2)) :=
        mul_le_mul h1 h2 (hf _) (by positivity)
      _ = (i:ℝ) * f i := by ring
      _ ≤ C := ih i (by omega)

theorem product_rate {f g : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hp : ∀ j, 0 ≤ g j)
    (hstep : ∀ i j, f (i+j) ≤ f i * g j) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => (k:ℝ) * f k) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := product_bound hf hstep hg
  have h : Tendsto (fun k : ℕ => 3*C*g k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hg.const_mul (3*C)
  have b (k j : ℕ) (hj : j ≤ 3*k) (he : k ≤ j) :
      (j:ℝ)*f j ≤ 3*C*g (j-k) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [Nat.add_sub_cancel_left]
    have h1 : ((k+m:ℕ):ℝ) ≤ 3*(k:ℝ) := by exact_mod_cast hj
    apply (mul_le_mul h1 (hstep k m) (hf _) (by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_right (hC k) (hp m)]
  apply join_halves
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
    · exact Eventually.of_forall fun i => mul_nonneg (Nat.cast_nonneg _) (hf _)
    · filter_upwards with k
      have h1 := b k (2*k) (by omega) (by omega)
      rwa [show 2*k-k=k by omega] at h1
  · have h' := h.comp (tendsto_add_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h' ?_ ?_
    · exact Eventually.of_forall fun i => mul_nonneg (Nat.cast_nonneg _) (hf _)
    · filter_upwards [eventually_gt_atTop 0] with k hk
      have h1 := b k (2*k+1) (by omega) (by omega)
      rw [show 2*k+1-k=k+1 by omega] at h1
      exact h1

theorem damped (ht : 0 < t) (hu : Good (D t n) u 0) :
    Tendsto (fun k : ℕ => (k:ℝ) * ‖D t n * kernel t n ^ k‖) atTop (𝓝 0) := by
  have h := (all_limit ht hu).sub_const (project u)
  rw [sub_self] at h
  apply product_rate (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) _
    (tendsto_zero_iff_norm_tendsto_zero.mp h)
  intro i j
  have hp : kernel t n ^ i * project u = project u := by
    induction i with
    | zero => rw [pow_zero,one_mul]
    | succ i ih => rw [pow_succ',Matrix.mul_assoc,ih,project_fixed ht hu]
  have h1 := norm_mul_le (D t n * kernel t n ^ i) (kernel t n ^ j - project u)
  rwa [mul_sub,Matrix.mul_assoc,Matrix.mul_assoc,hp,project_zero hu,sub_zero,← pow_add] at h1

end
end Theory.KitaevCut.Accum
