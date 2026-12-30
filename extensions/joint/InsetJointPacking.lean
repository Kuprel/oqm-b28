import InsetJointPositions

/-!
# Packing the intervals around eligible cuts
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

variable {p q : Pair} {w : Word}

def positions (p : Pair) : Finset ℕ :=
  (range (width p + 2)).image (fun k => beginAt p + k)

theorem bounds {i : ℕ} (hi : i ∈ positions p) :
    beginAt p ≤ i ∧ i ≤ p.1.length + right p + 1 := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  have := left_le p
  rw [mem_range,width] at hk
  unfold beginAt
  omega

theorem disjoint (w : Word) : (↑(eligible w) : Set Pair).PairwiseDisjoint positions := by
  intro p hp q hq hne
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨h0,h1⟩ := bounds hi
  obtain ⟨h2,h3⟩ := bounds hj
  rcases lt_trichotomy p.1.length q.1.length with h | h | h
  · exact (space hp hq h).not_ge (h2.trans h1)
  · obtain ⟨he,hf⟩ := List.append_inj
      ((mem_eligible.mp hp).1.trans (mem_eligible.mp hq).1.symm) h
    exact hne (Prod.ext he (List.cons.inj hf).2)
  · exact (space hq hp h).not_ge (h0.trans h3)

theorem packed (w : Word) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ p ∈ eligible w, ∑ k ∈ range (width p+2), f (beginAt p+k) ≤
      ∑ i ∈ range (w.length+1), f i := by
  have hsub : (eligible w).biUnion positions ⊆ range (w.length+1) := by
    intro i hi
    obtain ⟨p,hp,hi⟩ := mem_biUnion.mp hi
    have ht := lengths hp
    have h0 := (bounds hi).2
    have hu := right_le p
    rw [mem_range]
    omega
  have h := sum_le_sum_of_subset_of_nonneg (f := f) hsub (fun x _ _ => hf x)
  rw [sum_biUnion (disjoint w)] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun p _ => ?_
  exact (sum_image (show Function.Injective (fun k : ℕ => beginAt p+k)
    from fun _ _ => Nat.add_left_cancel).injOn).symm

theorem packed_count (w : Word) :
    ∑ p ∈ eligible w, weight (width p) ≤ w.length + (1:ℝ) := by
  have h := packed w (fun _ => 1) (fun _ => zero_le_one)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one] at h
  apply le_trans _ h
  apply sum_le_sum
  intro p _
  have h2 : ratio^2 ≤ 1 := pow_le_one₀ ratio_pos.le ratio_lt.le
  calc
    _ ≤ ∑ _k ∈ range (width p+2), (1:ℝ) :=
      sum_le_sum fun k _ => pow_le_one₀ (sq_nonneg _) h2
    _ = _ := by simp

end
end Theory.KitaevCut.Inset.Joint
