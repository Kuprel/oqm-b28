import InsertionsBudget

/-! An all-length lower bound on the ordinary return mass from paths that stay singletons. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Insertions
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}

theorem one_eval_nn {f : ℕ[X]} (hs : 0 ≤ s) : 0 ≤ atOne s f := by
  change 0 ≤ eval₂ _ _ f
  rw [eval₂_eq_sum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs _)

theorem plug_nn (hs : 0 ≤ s) (f : Two) : 0 ≤ plug s s f := by
  change 0 ≤ eval₂ _ _ f
  rw [eval₂_eq_sum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (one_eval_nn hs) (pow_nonneg hs _)

theorem lone_mass (n k : ℕ) :
    (1 - 1/(n+3:ℝ))^k ≤ retMass 0 n k := by
  rw [ret_plug,le_div_iff₀ (by positivity)]
  obtain ⟨g,hg⟩ := ends_lower n k
  rw [hg,map_add]
  refine le_add_of_le_of_nonneg ?_ (plug_nn le_rfl g)
  simp only [map_mul,map_natCast,map_pow,lone,map_add,plug_X,plug_CX]
  push_cast
  rw [pow_succ,← mul_assoc,← mul_pow]
  have he : (1-1/(n+3:ℝ))*(n+3) = n+2 := by field_simp;ring
  rw [he]
  simp only [add_zero,mul_zero]
  exact le_of_eq (mul_comm _ _)

theorem early (n k : ℕ) : (n+3:ℝ)-k ≤ (n+3:ℝ)*retMass 0 n k := by
  have he : -2 ≤ -(1/(n+3:ℝ)) := by
    rw [le_neg, div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h := (one_add_mul_le_pow he k).trans (lone_mass n k)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (show 0 ≤ (n+3:ℝ) by positivity))
  field_simp
  linarith

def totalMass (n k : ℕ) := ∑ m ∈ Finset.range k, retMass 0 n m

theorem mass_lower (hk : n+3 ≤ k) : (n+4:ℝ)/2 ≤ totalMass n k := by
  have ht := Finset.sum_le_sum (s:=Finset.range (n+3)) fun m _ => early n m
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ← Finset.mul_sum] at ht
  push_cast at ht
  have hs : (∑ i ∈ Finset.range (n+3), (i:ℝ))*2 = (n+3:ℝ)*(n+2:ℝ) := by
    have h : (∑ i ∈ Finset.range (n+3), i)*2 = (n+3)*(n+2) :=
      Finset.sum_range_id_mul_two (n+3)
    have h' := congrArg (fun t : ℕ => (t:ℝ)) h
    push_cast at h'
    exact h'
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hk) (fun i _ _ => ret_nn le_rfl n i))
  apply le_of_mul_le_mul_left _ (show 0 < (n+3:ℝ) by positivity)
  linarith only [ht,hs]

end
end Theory.KitaevPauli.Ring.Insertions
