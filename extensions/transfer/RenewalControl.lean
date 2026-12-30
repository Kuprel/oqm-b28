import RenewalGeometric

/-!
# Exponential length transfer from two envelope bounds

A uniform bound on the weighted supremum over lengths at both a
smaller radius and a larger radius forces exponential decay in the
distance between input and output lengths at the middle radius.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Transfer
open Galerkin Newton
noncomputable section

def Controlled (p K : ℝ) (F : Series → Series) : Prop :=
  ∀ {u : Series} {c : ℝ}, 0 ≤ c → Within p c u → Within p (K*c) (F u)

def Control (p : ℝ) (F : Series → Series) : Prop :=
  ∃ K, 0 ≤ K ∧ Controlled p K F

def LinearOn (r : ℝ) (F : Series → Series) : Prop :=
  ∀ {u v} (a : ℝ), Weighted r u → Weighted r v → F (u-a • v) = F u-a • F v

variable {p q r a K L : ℝ} {F : Series → Series}

theorem one_layer (hp : 0 < p) (h : Controlled p K F) (u : Series) (m n : ℕ) :
    levelNorm p (F (single n u)) m ≤ K*levelNorm p u n := by
  apply h (level_nonneg hp.le _ _)
  intro j
  rw [size_single]
  split
  · subst j; exact le_rfl
  · simpa using level_nonneg hp.le u n

theorem rising (hp : 0 < p) (hr : 0 < r) (hk : 0 ≤ K) (ha : p/r ≤ a)
    (h : Controlled p K F) (u : Series) {m n : ℕ} (hm : m ≤ n) :
    levelNorm r (F (single n u)) m ≤ kernel a K m n * levelNorm r u n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  have ht := mul_le_mul_of_nonneg_left (one_layer hp h u m (m+k))
    (show 0 ≤ (r/p)^m by positivity)
  rw [kernel, Nat.dist_eq_sub_of_le (Nat.le_add_right m k), Nat.add_sub_cancel_left]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha k) hk)
      (level_nonneg hr.le u (m+k)))
  unfold levelNorm at ht ⊢
  rw [pow_add] at ht
  rw [pow_add]
  convert ht using 1 <;> simp only [div_pow] <;> field_simp

theorem falling (hq : 0 < q) (hr : 0 < r) (hk : 0 ≤ K) (ha : r/q ≤ a)
    (h : Controlled q K F) (u : Series) {m n : ℕ} (hm : n ≤ m) :
    levelNorm r (F (single n u)) m ≤ kernel a K m n * levelNorm r u n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  have ht := mul_le_mul_of_nonneg_left (one_layer hq h u (n+k) n)
    (show 0 ≤ (r/q)^(n+k) by positivity)
  rw [kernel, Nat.dist_eq_sub_of_le_right (Nat.le_add_right n k), Nat.add_sub_cancel_left]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha k) hk)
      (level_nonneg hr.le u n))
  unfold levelNorm at ht ⊢
  simp only [pow_add,div_pow] at ht ⊢
  convert ht using 1 <;> field_simp

theorem Controlled.larger (h : Controlled p K F) (hk : K ≤ L) : Controlled p L F := by
  intro u c hc hu n
  exact (h hc hu n).trans (mul_le_mul_of_nonneg_right hk hc)

theorem transfers (hp : 1 < p) (hr : p < r) (hq : r < q)
    (h : Control p F) (g : Control q F) :
    ∃ (k : Table) (D : ℝ), (∀ m n, 0 ≤ k m n) ∧
      Sums D (fun m n => k m n*stepSize m n) ∧
      ∀ u m n, levelNorm r (F (single n u)) m ≤ k m n * levelNorm r u n := by
  obtain ⟨K,hk,hl⟩ := h
  obtain ⟨L,_,hu⟩ := g
  have p0 : 0 < p := by linarith
  have r0 := p0.trans hr
  have q0 := r0.trans hq
  let a := max (p/r) (r/q)
  have ha : 0 ≤ a := le_max_of_le_left (by positivity)
  have hb : a < 1 := max_lt ((div_lt_one r0).mpr hr) ((div_lt_one q0).mpr hq)
  have hm : 0 ≤ max K L := le_max_of_le_left hk
  obtain ⟨D,hd⟩ := moment ha hb hm
  refine ⟨kernel a (max K L),D,positive ha hm,hd, fun u m n => ?_⟩
  rcases le_total m n with hn|hn
  · exact rising p0 r0 hm (le_max_left _ _) (hl.larger (le_max_left _ _)) u hn
  · exact falling q0 r0 hm (le_max_right _ _) (hu.larger (le_max_right _ _)) u hn

end
end Theory.KitaevCut.Renewal.Transfer
