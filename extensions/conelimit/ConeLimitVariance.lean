import ConeLimitCell

/-!
# A variance bound on the cycle
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Theory.KitaevPauli.Ring.ConeLimit
open InverseCone ConeWeights ConeSquare KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}

variable [NeZero N]

def near (i : Fin N) : Finset (Fin N) :=
  {i,i+1,i+1+1,i-1,i-1-1}

theorem near_card (i : Fin N) : (near i).card ≤ 5 := by
  unfold near
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact le_of_eq (Finset.card_singleton _)

theorem far_flip (a : ℝ) (i j : Fin N)
    (h0 : j ≠ i) (h1 : j+1 ≠ i) (h2 : j+1+1 ≠ i) (x : Bits N) :
    centered a j (flip i x) = centered a j x := by
  unfold centered step
  rw [flip_other h0,flip_other h1,flip_other h2]

theorem no_overlap (hN : 2 < N) (a : ℝ) (i j : Fin N) (h : j ∉ near i) :
    avg (fun x => centered a i x * centered a j x) = 0 := by
  simp only [near,Finset.mem_insert,Finset.mem_singleton] at h
  push Not at h
  rcases h with ⟨h0,h1,h2,h3,h4⟩
  have d : j+1 ≠ i := fun e => h3 (eq_sub_of_add_eq e)
  have e : j+1+1 ≠ i := fun e => h4 (eq_sub_of_add_eq (eq_sub_of_add_eq e))
  refine centered_avg hN a i (centered a j) (far_flip _ _ _ h0 d e) ?_ ?_
  · exact far_flip _ _ _ h1 (fun v => h0 (add_right_cancel v))
      (fun v => d (add_right_cancel v))
  exact far_flip _ _ _ h2 (fun v => h1 (add_right_cancel v))
    (fun v => h0 (add_right_cancel (add_right_cancel v)))

def fluct (a : ℝ) (x : Bits N) : ℝ := ∑ i, centered a i x

theorem variance (hN : 2 < N) (ha : a = 5/11 ∨ a = 1/2) :
    avg (fun x : Bits N => fluct a x ^ 2) ≤
      20 * N * ∑ x : Bits N, weight x := by
  let U (i j : Fin N) := avg (fun x => centered a i x * centered a j x)
  have w : 0 ≤ ∑ x : Bits N, weight x := Finset.sum_nonneg fun x _ => (weight_pos x).le
  have upper (i j : Fin N) : U i j ≤ 4 * ∑ x : Bits N, weight x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_comm 4]
    have h := mul_le_mul (centered_bound ha i x) (centered_bound ha j x)
      (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h
    apply mul_le_mul_of_nonneg_left _ (weight_pos _).le
    linarith only [(le_abs_self _).trans h]
  have row (i : Fin N) : ∑ j, U i j ≤ 20 * ∑ x : Bits N, weight x := by
    rw [← Finset.sum_subset (Finset.subset_univ (near i))
      (fun j _ hj => no_overlap hN a i j hj)]
    refine (Finset.sum_le_sum fun j _ => upper i j).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    have hc : ((near i).card : ℝ) ≤ 5 := by exact_mod_cast near_card i
    linarith only [mul_le_mul_of_nonneg_right hc w]
  calc
    _ = ∑ i, ∑ j, U i j := by
        simp only [U,avg,fluct,pow_two,Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ _i : Fin N, 20 * ∑ x : Bits N, weight x := Finset.sum_le_sum fun i _ => row i
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring

theorem restricted_variance (hN : 2 < N) (ha : a = 5/11 ∨ a = 1/2) :
    avg (fun x : Bits N => fluct a x ^ 2) ≤ 100 * N * nsq (trial N) := by
  apply (variance hN ha).trans
  linarith only [mul_le_mul_of_nonneg_left (full_size N) (Nat.cast_nonneg (α := ℝ) N)]

end
end Theory.KitaevPauli.Ring.ConeLimit
