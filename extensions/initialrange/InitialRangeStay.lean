import InitialRangePascal

/-!
# Returns that never select the occupied site
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.InitialRange
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Forward WalkGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

theorem stay_point (i : Fin (n+3)) (l : ℕ) :
    (n+2)^l ≤ (visits n l (point i)).coeff 0 := by
  induction l with
  | zero => simp [visits,targets_point]
  | succ l ih =>
    rw [visits,Polynomial.finsetSum_coeff]
    calc
      _ = ∑ _j ∈ Finset.univ.erase i, (n+2)^l := by
        rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ,Fintype.card_fin,smul_eq_mul,pow_succ,mul_comm]
        rfl
      _ ≤ ∑ j ∈ Finset.univ.erase i,
          (advance ((point i).1 j) (visits n l (point i))
            (visits n l (turn j (point i)))).coeff 0 := by
        refine Finset.sum_le_sum fun j hj => ?_
        simpa [advance,empty_site i j (Finset.mem_erase.mp hj).1] using ih
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.erase_subset i _)

theorem stay_count (n l : ℕ) :
    (n+3)*(n+2)^l ≤ ret n l 0 := by
  rw [ret,returns,Polynomial.finsetSum_coeff]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i => fun _ => stay_point (n := n) i l

theorem stay_ratio (n l : ℕ) :
    (1-(sites n)⁻¹)^l ≤ D n l 0 := by
  have hp := sites_pos n
  have h : sites n * (sites n-1)^l ≤ (ret n l 0:ℝ) := by
    have he : sites n - 1 = ((n+2:ℕ):ℝ) := by unfold sites; push_cast; ring
    rw [he,sites]
    exact_mod_cast stay_count n l
  rw [D_ratio,le_div_iff₀ (by positivity),pow_succ,← mul_assoc,← mul_pow,
    sub_mul,one_mul,inv_mul_cancel₀ hp.ne',mul_comm]
  exact h

theorem stay_linear (n l : ℕ) :
    1 - (l:ℝ) / sites n ≤ D n l 0 := by
  have h : (sites n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sites_lb n])
  have hg := one_add_mul_le_pow (a := -(sites n)⁻¹) (by linarith) l
  rw [← sub_eq_add_neg,mul_neg,← sub_eq_add_neg,← div_eq_mul_inv] at hg
  exact hg.trans (stay_ratio n l)

theorem mass_first (n : ℕ) :
    sites n ≤ ∑ l ∈ Finset.range (n+3), 2*D n l 0 := by
  have h := Finset.sum_le_sum (s := Finset.range (n+3)) fun l _ => stay_linear n l
  have hf := Finset.sum_range_reflect (fun (l : ℕ) => (l:ℝ)) (n+3)
  have he : ∑ l ∈ Finset.range (n+3), ((n+3-1-l:ℕ):ℝ) =
      ∑ l ∈ Finset.range (n+3), (sites n - 1 - (l:ℝ)) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have := Finset.mem_range.mp hl
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one,sites]
  rw [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ← show sites n = ((n+3:ℕ):ℝ) from rfl] at hf
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_one,← Finset.sum_div,← show sites n = ((n+3:ℕ):ℝ) from rfl] at h
  rw [← Finset.mul_sum]
  have hp := sites_pos n
  field_simp at h
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,hf,hp]

end
end Theory.KitaevPauli.Ring.InitialRange
