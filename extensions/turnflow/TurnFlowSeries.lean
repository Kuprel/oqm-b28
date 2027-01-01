import TurnFlowTest

/-!
# Allowing a size-dependent bound whenever its reciprocal series diverges
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.TurnFlow
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {u y w : V n} {v : V (n+1)} {K c b : ℝ}


open Turn KinkSquare


theorem reciprocal (hc : 0 < c) (hct : c ≤ t) (htr : t < r) (hb : 0 < b)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0)
    (h : flux u ⬝ᵥ added v ≤ b * (u ⬝ᵥ added v)) : 1/b ≤ (r-t)*(1/c^3) := by
  have ht := hc.trans_le hct
  have hr := ht.trans htr
  have hi := sub_pos.mpr htr
  have he := mul_le_mul_of_nonneg_left h hi.le
  rw [increment ht hr hu hv,← mul_assoc] at he
  have ha := added_pos ht hr hu hv
  have hj := le_of_mul_le_mul_right he ha
  have hd : c^3 ≤ (r-t)*b := by
    apply le_trans _ hj
    have e : c ≤ ((n:ℝ)+1)*(r-t)+r :=
      le_trans (hct.trans htr.le) (le_add_of_nonneg_left (by positivity))
    rw [pow_succ,sq]
    gcongr
    exact hct.trans htr.le
  rw [← mul_div_assoc,one_div,inv_le_iff_one_le_mul₀ hb]
  field_simp
  linarith only [hd]

def cost (k : ℕ → ℝ) (n : ℕ) : ℝ := 1 / ((4+2*k n)*((n:ℝ)+1))

theorem selected_sum {N : ℕ} {z : ℕ → ℝ} {S : Set ℕ} {k : ℕ → ℝ}
    (h : Chain N b z) (hk : ∀ i, 0 ≤ k i)
    (hS : ∀ i ∈ S, ¬ witness (k i) i) :
    Summable (S.indicator (cost k)) := by
  obtain ⟨x,hx⟩ := h.unit_vectors
  have hc := (h.root 0).1
  apply (summable_nat_add_iff N).mp
  refine Summable.of_nonneg_of_le ?_ ?_ (h.variation.mul_right (1/(z 0)^3))
  · intro i
    by_cases hi : i+N ∈ S
    · rw [indicator_of_mem hi,cost]
      have := hk (i+N)
      positivity
    · rw [indicator_of_notMem hi]
  intro i
  rw [Nat.add_comm i N]
  have ht := (h.root i).1
  have htr := h.grows i.lt_succ_self
  have hr := h.bounded (i+1)
  by_cases hi : N+i ∈ S
  · rw [indicator_of_mem hi,cost]
    have hp := hk (N+i)
    apply reciprocal hc (h.grows.monotone (Nat.zero_le i)) htr (by positivity)
      (hx i).1 (hx (i+1)).1
    by_contra! hf
    exact hS _ hi ⟨_,_,_,_,ht,htr,hr,h.inside i,h.inside (i+1),(hx i).1,(hx (i+1)).1,
      (hx i).2,(hx (i+1)).2,hf,negative ht htr hr hp (hx i).1 (hx (i+1)).1 hf⟩
  · rw [indicator_of_notMem hi]
    exact mul_nonneg (sub_nonneg.mpr htr.le) (by positivity)

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem single_series {k : ℕ → ℝ} {S : Set ℕ} (hk : ∀ i, 0 ≤ k i)
    (hd : ¬ Summable (S.indicator (cost k))) (hs : ∀ i ∈ S, ¬ witness (k i) i) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,_,h⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr fail)
  exact hd (selected_sum h hk hs)

theorem single_sparse_certificate {k : ℕ → ℝ} {S : Set ℕ} (hk : ∀ i, 0 ≤ k i)
    (hd : ¬ Summable (S.indicator (cost k))) (hs : ∀ i ∈ S, covered i (k i)) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 :=
  single_series hp hk hd (fun i hi => excludes (hs i hi))

end
end Theory.KitaevCut.TurnFlow
