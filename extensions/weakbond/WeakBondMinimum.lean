import WeakBondReturn

/-! At a root the sum of bond expectations controls the field derivative. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WeakBond
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h q : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap


def expectation (u : V n) (i : ℕ) := u ⬝ᵥ (skip n i *ᵥ u)

theorem euler (ht : 0 < t) (hu : Good (D t n) u 0) :
    2 * BondMoment.slope u 0 + ∑ i ∈ range n, expectation u i =
      (1+t) * (u ⬝ᵥ (direction n *ᵥ u)) := by
  have b : (∑ i ∈ range n, expectation u i) =
      (∑ i ∈ range n, BondMoment.slope u (i+1)) + 2 * totalMark u := by
    rw [totalMark,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i hi => expand_skip (mem_range.mp hi) u
  have a : u ⬝ᵥ (direction n *ᵥ u) =
      (∑ i ∈ range n, BondMoment.slope u (i+1)) + BondMoment.slope u 0 := by
    rw [← OneField.total,sum_mulVec,dotProduct_sum,sum_range_succ']
    rfl
  linarith only [a,b,MarkedOverlap.value ht hu]

theorem reflect (ht : 0 < t) (hu : Good (D t n) u s) (idx : i < n) :
    expectation u i = expectation u (n-1-i) := by
  have e := ReflectCut.iso u (skip n i *ᵥ u)
  rw [reflect_skip idx,ReflectCut.fixed ht hu] at e
  exact e.symm

theorem first_pos {v' : V (n+1)} (ht : 0 < t) (hu : Good (D t (n+1)) v' s) :
    0 < expectation v' 0 := by
  have g := site ht (n+1)
  have hp := hu.pos g.neg g.conn
  have p (x : V n) (hx : ∀ z, 0 < x z) : 0 < x ⬝ᵥ (T n *ᵥ x) := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro a _
    obtain ⟨y,hy⟩ := T_row (site ht n) a
    exact mul_pos (hx a) (Finset.sum_pos'
      (fun j _ => mul_nonneg ((site ht n).tpos a j) (hx _).le)
      ⟨y,mem_univ _,mul_pos (((site ht n).tpos a y).lt_of_ne (Ne.symm hy)) (hx _)⟩)
  have d (x y : V (n+1)) : x ⬝ᵥ y = lo x ⬝ᵥ lo y + hi x ⬝ᵥ hi y := dot_sum x y
  rw [expectation,d,skip_start_lo,skip_start_hi]
  exact add_pos (p _ (fun a => hp (Sum.inl a))) (p _ (fun a => hp (Sum.inr a)))

theorem minimum (hn : 2 ≤ n) (ht : 0 < t) (hu : Good (D t n) u 0)
    (hw : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) :
    ∃ i, 0 < i ∧ 2*i < n ∧ expectation u i < 0 ∧
      (∀ j < n, expectation u i ≤ expectation u j) ∧
      2 * (BondMoment.slope u 0 + expectation u 0) + ((n:ℝ)-2) * expectation u i ≤ 0 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  obtain ⟨j,hj,h⟩ := Finset.exists_min_image (range (m+2)) (expectation u)
    (Finset.nonempty_range_iff.mpr (by omega))
  have hle : j < m+2 := mem_range.mp hj
  have hmin (a : ℕ) (ha : a < m+2) : expectation u j ≤ expectation u a :=
    h a (mem_range.mpr ha)
  have a := (euler ht hu).trans_le (mul_nonpos_of_nonneg_of_nonpos (by linarith) hw)
  have eq : expectation u (m+1) = expectation u 0 := by
    rw [reflect ht hu (by omega : m+1 < m+2),show m+2-1-(m+1) = 0 by omega]
  rw [sum_range_succ,sum_range_succ',eq] at a
  have b : ∑ _ ∈ range m, expectation u j ≤ ∑ k ∈ range m, expectation u (k+1) :=
    sum_le_sum fun k hk => hmin _ (by have := mem_range.mp hk; omega)
  simp only [sum_const,card_range,nsmul_eq_mul] at b
  have bound : 2 * (BondMoment.slope u 0 + expectation u 0) +
      (↑(m+2 : ℕ)-2 : ℝ) * expectation u j ≤ 0 := by
    push_cast
    linarith only [a,b]
  have f : 0 < BondMoment.slope u 0 := OneField.first_pos ht hu
  have l : 0 < expectation u 0 := first_pos ht hu
  have neg : expectation u j < 0 := by
    by_contra! nn
    linarith only [a,b,f,l,mul_nonneg (Nat.cast_nonneg m) nn]
  have pos : 0 < j := Nat.pos_of_ne_zero fun hz => by
    rw [hz] at neg
    exact neg.not_ge l.le
  by_cases e : 2*j < m+2
  · exact ⟨j,pos,e,neg,hmin,bound⟩
  · have k : j ≠ m+1 := fun he => by
      rw [he,eq] at neg
      exact neg.not_ge l.le
    rw [reflect ht hu hle] at neg hmin bound
    exact ⟨m+2-1-j,by omega,by omega,neg,hmin,bound⟩

end
end Theory.KitaevCut.WeakBond
