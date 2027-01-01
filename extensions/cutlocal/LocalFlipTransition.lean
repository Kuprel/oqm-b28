import LocalFlipSlices

/-!
# An obstruction to a second transition
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.LocalFlip
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Occup
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def Interior (n : ℕ) (t : ℝ) (u : Cube n → ℝ) : Prop :=
  t ∈ Ioo (firstRoot n) (lastRoot n) ∧ Good (D t n) u 0

def AtSize (n : ℕ) : Prop :=
  ∀ k j, k+1+j = n → ∀ t u, Interior (k+1+j) t u → ∀ x, 0 ≤ slice k j u x

theorem total_ok {u : Cube n → ℝ} (hu : Interior n t u) (h : AtSize n) : 0 ≤ total u := by
  refine sum_nonneg ?_
  intro j hj
  have hj := mem_range.mp hj
  obtain ⟨k,hk⟩ : ∃ k, k+1+j=n := ⟨n-(j+1),by omega⟩
  subst n
  rw [term_sum]
  exact sum_nonneg (fun x _ => h k j rfl t u hu x)

theorem negative_slice {u : Cube (k+1+j) → ℝ}
    (h : term (k+1+j) u j < 0) : ∃ x, slice k j u x < 0 := by
  by_contra! hn
  rw [term_sum] at h
  exact h.not_ge (sum_nonneg (fun x _ => hn x))

theorem deficit {u : Cube n → ℝ} (ht : 0 < t) (hu : Good (D t n) u 0)
    (hd : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) :
    ∃ j < n, term n u j < 0 ∧ (n:ℝ)*term n u j ≤ -firstFlip u := by
  have hp := firstFlip_pos (hu.pos (site ht n).neg (site ht n).conn)
  have hs : total u ≤ -firstFlip u := by
    have := mul_nonpos_of_nonneg_of_nonpos ht.le hd
    linarith [pairing_eq hu]
  have hn : 0 < n := by
    by_contra! h
    have he : total u = 0 := by
      have e : range n = ∅ := by simp [Nat.eq_zero_of_le_zero h]
      rw [total,e,sum_empty]
    linarith
  have hx : (range n).Nonempty := ⟨0,mem_range.mpr hn⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image (range n) (term n u) hx
  have hsmall : (n:ℝ)*term n u j ≤ total u := by
    have h₁ := sum_le_sum (fun i hi => hmin i hi)
    simpa only [total,sum_const,card_range,nsmul_eq_mul] using h₁
  exact ⟨j,mem_range.mp hj,neg_of_mul_neg_right (lt_of_le_of_lt
    (hsmall.trans hs) (neg_neg_of_pos hp)) (by positivity),hsmall.trans hs⟩

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem single_of_total (h : ∀ M : ℕ, ∃ n ≥ M, ∀ t u, Interior n t u → 0 ≤ total u) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_root_direction hp
  intro M
  obtain ⟨n,hm,hn⟩ := h M
  exact ⟨n,hm,fun t ht u hu => pairing_pos (lt_trans (firstRoot_least n).1.1 ht.1)
    hu (hn t u ⟨ht,hu⟩)⟩

theorem single_of_slices (h : ∀ M : ℕ, ∃ n ≥ M, AtSize n) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_total hp
  intro M
  obtain ⟨n,hm,hn⟩ := h M
  exact ⟨n,hm,fun _ _ hu => total_ok hu hn⟩

theorem failure (h : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∃ M : ℕ, ∀ n ≥ M, ∃ k j, k+1+j = n ∧
      ∃ t u, Interior (k+1+j) t u ∧ ∃ x, slice k j u x < 0 := by
  have h' := mt (single_of_slices hp) h
  unfold AtSize at h'
  push Not at h'
  exact h'

end
end Theory.KitaevCut.LocalFlip
