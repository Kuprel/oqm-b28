import RenewalCuts

/-!
# Disjoint intervals attached to eligible cuts

With an eligible pair (a,b), use the initial separator, every leading
zero in b, and one additional index. The resulting intervals are disjoint.
Both the forward and reversed geometric sums of their weights have the
same bound.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Separator
open Finset
noncomputable section

variable {p q : Pair} {w : Word}

theorem lengths (h : p ∈ eligible w) : w.length = p.1.length + 1 + p.2.length := by
  rw [← (mem_eligible.mp h).1]
  simp [join]
  omega

def interval (p : Pair) : Finset ℕ :=
  (range (initial p.2 + 2)).image (fun k => p.1.length+k)

theorem interval_mem {i : ℕ} (hi : i ∈ interval p) :
    p.1.length ≤ i ∧ i ≤ p.1.length + initial p.2 + 1 := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  rw [mem_range] at hk
  omega

theorem disjoint (w : Word) : (↑(eligible w) : Set Pair).PairwiseDisjoint interval := by
  intro p hp q hq hne
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨h0,h1⟩ := interval_mem hi
  obtain ⟨h2,h3⟩ := interval_mem hj
  rcases lt_trichotomy p.1.length q.1.length with h | h | h
  · have := gap hp hq h
    omega
  · obtain ⟨he,hf⟩ := List.append_inj
      ((mem_eligible.mp hp).1.trans (mem_eligible.mp hq).1.symm) h
    exact hne (Prod.ext he (List.cons.inj hf).2)
  · have := gap hq hp h
    omega

theorem packing (w : Word) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ p ∈ eligible w, ∑ k ∈ range (initial p.2+2), f (p.1.length+k) ≤
      ∑ i ∈ range (w.length+1), f i := by
  have hsub : (eligible w).biUnion interval ⊆ range (w.length+1) := by
    intro i hi
    obtain ⟨p,hp,hi⟩ := mem_biUnion.mp hi
    have ht := lengths hp
    have h0 := (interval_mem hi).2
    have hu := initial_le p.2
    rw [mem_range]
    omega
  have h := sum_le_sum_of_subset_of_nonneg (f := f) hsub (fun x _ _ => hf x)
  rw [sum_biUnion (disjoint w)] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun p _ => ?_
  exact (sum_image (show Function.Injective (fun k : ℕ => p.1.length+k)
    from fun _ _ => Nat.add_left_cancel).injOn).symm

def ratio : ℝ := (1.0125:ℝ)/1.01325

def weight (j : ℕ) : ℝ := ∑ k ∈ range (j+2), (ratio^2)^(k+1)

theorem ratio_pos : 0 < ratio := by norm_num [ratio]

theorem ratio_lt : ratio < 1 := by norm_num [ratio]

theorem weight_pos (j : ℕ) : 0 < weight j := by
  have := ratio_pos
  exact sum_pos (fun i _ => by positivity) ⟨0, mem_range.mpr (by omega)⟩

theorem weight_total (w : Word) :
    ∑ p ∈ eligible w, weight (initial p.2) ≤ w.length + (1:ℝ) := by
  have h := packing w (fun _ => 1) (fun _ => zero_le_one)
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at h
  apply le_trans _ h
  apply sum_le_sum
  intro p _
  have h2 : ratio^2 ≤ 1 := pow_le_one₀ ratio_pos.le ratio_lt.le
  calc
    _ ≤ ∑ _k ∈ range (initial p.2+2), (1:ℝ) :=
      sum_le_sum fun k _ => pow_le_one₀ (sq_nonneg _) h2
    _ = _ := by simp

theorem reverse_sum (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), f (n-i) = ∑ i ∈ range (n+1), f i := by
  apply sum_bij (fun i _ => n-i)
  · intro i _
    rw [mem_range]
    omega
  · intro i hi j hj he
    rw [mem_range] at hi hj
    omega
  · intro i hi
    rw [mem_range] at hi
    refine ⟨n-i, mem_range.mpr (by omega), ?_⟩
    omega
  · intro i _
    rfl

variable {z : ℝ}

theorem packing_left (w : Word) (hz : ratio ≤ z) :
    ∑ p ∈ eligible w, (z^2)^p.1.length * weight (initial p.2) ≤
    ∑ i ∈ range (w.length+1), (z^2)^i := by
  apply le_trans _ (packing w (fun i => (z^2)^i) (fun _ => by positivity))
  refine sum_le_sum fun p _ => ?_
  rw [weight, Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [pow_add (z^2)]
  have ht := pow_le_pow_left₀ ratio_pos.le hz 2
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one₀ ratio_pos.le ratio_lt.le)
      (Nat.le_succ k)).trans (pow_le_pow_left₀ (sq_nonneg _) ht k)) (pow_nonneg (sq_nonneg z) _)

theorem packing_right (w : Word) (hz : ratio ≤ z) (hz1 : z ≤ 1) :
    ∑ p ∈ eligible w, (z^2)^p.2.length * weight (initial p.2) ≤
    ∑ i ∈ range (w.length+1), (z^2)^i := by
  rw [← reverse_sum (fun i => (z^2)^i)]
  apply le_trans _ (packing w (fun i => (z^2)^(w.length-i)) (fun _ => by positivity))
  refine sum_le_sum fun p hp => ?_
  rw [weight, Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  have ht := pow_le_pow_left₀ ratio_pos.le hz 2
  have h2 := pow_le_one₀ (n := 2) (ratio_pos.le.trans hz) hz1
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) ht (k+1))
    (pow_nonneg (sq_nonneg z) p.2.length)).trans
  rw [← pow_add]
  apply pow_le_pow_of_le_one (sq_nonneg _) h2
  have := lengths hp
  omega

end
end Theory.KitaevCut.Renewal.Separator
