import QuadraticCountsDistance

/-! A square-root bound for the total mass divided by the central term. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.QuadraticCounts
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open Insertions
open TiltedReturns
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}
variable {a b r t : ℝ}

theorem window_term (hi : i < l) (m j : ℕ) :
    (m:ℝ)*term l i j ≤ distTerm l i j +
      if j ∈ Finset.Ico (i-m) (i+m) then (m:ℝ)*term l i i else 0 := by
  by_cases h : j ∈ Finset.Ico (i-m) (i+m)
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_of_le (mul_nonneg (abs_nonneg _) (term_nn hi j))
      (mul_le_mul_of_nonneg_left (mode hi j) (by positivity))
  rw [ite_eq_right h,add_zero,distTerm]
  refine mul_le_mul_of_nonneg_right ?_ (term_nn hi j)
  simp only [Finset.mem_Ico] at h
  rcases le_or_gt (i+m) j with h'|h'
  · have ht : (i:ℝ)+m ≤ j := by exact_mod_cast h'
    linarith [le_abs_self ((j:ℝ)-i)]
  · have ht : (j:ℝ)+m ≤ i := by exact_mod_cast (show j+m ≤ i by omega)
    linarith [neg_le_abs ((j:ℝ)-i)]

theorem window_sum (hi : i < l) (m : ℕ) :
    (m:ℝ)*(1+odds l i)^l ≤ (2*i+2*(m:ℝ)^2)*term l i i := by
  have h := Finset.sum_le_sum (s:=Finset.range (l+1)) (fun j _ => window_term hi m j)
  rw [← Finset.mul_sum,term_sum,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.sum_const,
      nsmul_eq_mul] at h
  have hc : ((Finset.range (l+1) ∩ Finset.Ico (i-m) (i+m)).card:ℝ) ≤ 2*m := by
    have hh := Finset.card_le_card (Finset.inter_subset_right
      (s₁:=Finset.range (l+1)) (s₂:=Finset.Ico (i-m) (i+m)))
    rw [Nat.card_Ico] at hh
    exact_mod_cast (show (Finset.range (l+1) ∩ Finset.Ico (i-m) (i+m)).card ≤ 2*m by omega)
  have hh := mul_le_mul_of_nonneg_right hc
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (term_nn hi i))
  linarith only [h,hh,distance hi]

theorem mode_weight (hi : i < l) (hm : 0 < m) (hd : i ≤ m^2) :
    (1+odds l i)^l ≤ 4*m*term l i i := by
  have he : (i:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hd
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by positivity)
  linarith only [window_sum hi m,mul_le_mul_of_nonneg_right he (term_nn hi i)]

end
end Theory.KitaevPauli.Ring.QuadraticCounts
