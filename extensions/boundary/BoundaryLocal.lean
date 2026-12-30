import BoundaryZero

/-!
# A single transition is equivalent to a comparison of local observables

All three parameters in the comparison can be rational and fixed before
the limit over chain lengths. The comparison can have an error tending
to zero separately for each triple.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Boundary
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

open Finset

def Comparison (K d : ℝ) : Prop :=
  ∀ a b r : ℚ, 0 < (r:ℝ) → (r:ℝ) ≤ a → (a:ℝ) < b → (b:ℝ)-a < d →
    ∀ x : ℝ, 0 < x → ∀ᶠ n : ℕ in atTop, firstRoot n < a → (b:ℝ) < lastRoot n →
      deficit a r n ≤ K * deficit b r n + x

theorem compare_row (ha : 0 < a) (hm : 0 < m)
    (h : ∀ j ∈ range m, deficit a (point a m (j+1)) n ≤
      K * deficit b (point a m (j+1)) n + x) :
    row a a m n ≤ K*row b a m n + 2*a*x := by
  have hh := sum_le_sum h
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_range,nsmul_eq_mul] at hh
  unfold row
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*(a/m))).trans_eq
  field_simp

theorem compare_grid (ha : 0 < a) (hm : 0 < m)
    (h : ∀ i ∈ range m, ∀ j ∈ range m, deficit a (point a m (j+1)) (n+i) ≤
      K * deficit b (point a m (j+1)) (n+i) + x) :
    grid a a m n ≤ K*grid b a m n + m*(2*a*x) := by
  have hh := sum_le_sum fun i hi => compare_row ha hm (h i hi)
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_range,nsmul_eq_mul] at hh
  exact hh

theorem tests_of_comparison (h : Comparison K d) : Tests K d := by
  intro a b ha hab hd M
  let m := M+1
  have hm : 0 < m := Nat.succ_pos _
  let x : ℝ := (a:ℝ)/(2*m)
  have hx : 0 < x := by unfold x;positivity
  rcases le_or_gt (b:ℝ) lastLimit with hb|hb
  · have he : ∀ᶠ n : ℕ in atTop, ∀ j ∈ range m, firstRoot n < a →
        (b:ℝ) < lastRoot n → deficit a (point a m (j+1)) n ≤
        K * deficit b (point a m (j+1)) n + x := by
      apply (eventually_all_finset _).mpr
      intro j hj
      let r : ℚ := ((j+1:ℕ):ℚ)*(a/m)
      have eq : point a m (j+1) = (r:ℝ) := by unfold point r;push_cast;rfl
      have hr := point_range ha (mem_range.mp hj)
      rw [eq] at hr ⊢
      exact h a b r hr.1 hr.2 hab hd x hx
    obtain ⟨n,hn⟩ := eventually_atTop.1 he
    refine ⟨m,Nat.le_succ M,n+m,by omega,?_⟩
    rcases le_or_gt (a:ℝ) (firstRoot (n+m)) with hf|hf
    · exact .inl hf
    refine .inr (.inr ?_)
    have hv := compare_grid (b := (b:ℝ)) (K := K) (n := n+m) (x := x) ha hm
      (fun i _ j hj => hn (n+m+i) (by omega) j hj
        ((firstRoot_strictAnti.antitone (by omega : n+m ≤ n+m+i)).trans_lt hf)
        (hb.trans_lt (lastLimit_lt _)))
    have eq : (m:ℝ)*(2*(a:ℝ)*x) = (a:ℝ)^2 := by unfold x;field_simp
    have err : 0 ≤ error a := by unfold error;positivity
    linarith only [hv,eq,err]
  · obtain ⟨n,hn,hl⟩ := ((eventually_ge_atTop m).and
      (lastRoot_tendsto.eventually (Iio_mem_nhds hb))).exists
    exact ⟨m,Nat.le_succ M,n,hn,.inr (.inl (le_of_lt hl))⟩

theorem single_iff_comparison
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hK : 0 ≤ K) (hd : 0 < d) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔ Comparison K d := by
  refine ⟨?_,fun h => (single_iff_tests hp hK hd).mpr (tests_of_comparison h)⟩
  intro h a b r hr hra hab _ x hx
  have ha := hr.trans_le hra
  rcases le_or_gt (a:ℝ) lastLimit with hl|hl
  · have hz := (limit_zero_iff ha).mp (limit_interior hp h ha hl)
    filter_upwards [saturated ha hz hx] with n hn _ _
    exact (hn r ⟨hr.le,hra⟩).le.trans (le_add_of_nonneg_left
      (mul_nonneg hK (deficit_bounds (ha.trans hab) hr.le n).1))
  · filter_upwards [lastRoot_tendsto.eventually (Iio_mem_nhds (hl.trans hab))] with n hn _ hf
    exact False.elim (hf.not_ge (le_of_lt hn))

theorem single_of_bond_order
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hd : 0 < d)
    (h : ∀ a b r : ℚ, 0 < (r:ℝ) → (r:ℝ) ≤ a → (a:ℝ) < b → (b:ℝ)-a < d →
      ∀ᶠ n : ℕ in atTop, firstRoot n < a → (b:ℝ) < lastRoot n →
        bond b r n ≤ bond a r n) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply (single_iff_comparison hp zero_le_one hd).mpr
  intro a b r hr hra hab hgap x hx
  filter_upwards [h a b r hr hra hab hgap] with n hn hf hl
  unfold deficit
  linarith only [hn hf hl,hx]

end
end Theory.KitaevCut.Boundary
