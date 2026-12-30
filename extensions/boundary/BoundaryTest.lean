import BoundaryRational

/-!
# A test using only the first bond at rational couplings

The two bulk parameters may be arbitrarily close. Each comparison
uses the same first coefficient and the same starting length.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Boundary
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def Tests (K d : ℝ) : Prop :=
  ∀ a b : ℚ, 0 < (a:ℝ) → (a:ℝ) < b → (b:ℝ)-a < d →
    ∀ M : ℕ, ∃ m ≥ M, ∃ n ≥ m,
      (a:ℝ) ≤ firstRoot n ∨ lastRoot n ≤ (b:ℝ) ∨
      grid a a m n ≤ K*grid b a m n + error a + (a:ℝ)^2

theorem large_grids (ha : 0 < a) (hab : a < b) (hK : 0 ≤ K)
    (he : K*limit b < limit a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
      K*grid b a m n + error a + a^2 + c*m < grid a a m n := by
  let c := (limit a - K*limit b)/2
  have hc : 0 < c := by unfold c;linarith only [he]
  let D := 2*(error a+a^2) + K*(error b+a^2)
  have hh : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),hh.eventually_gt_atTop (D/c)] with m hm hm' n
  have h := (div_lt_iff₀ hc).mp hm'
  have h' := mul_le_mul_of_nonneg_left (upper_grid (ha.trans hab) ha.le hab.le hm n) hK
  unfold D c at h
  unfold c
  linarith only [lower_grid ha hm n,h',h]

theorem obstruction
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0)
    (hK : 0 ≤ K) (hd : 0 < d) :
    ∃ a b : ℚ, 0 < (a:ℝ) ∧ (a:ℝ) < b ∧ (b:ℝ)-a < d ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ n ≥ m,
        firstRoot n < a ∧ (b:ℝ) < lastRoot n ∧
        K*grid b a m n + error a + (a:ℝ)^2 + c*m < grid a a m n := by
  obtain ⟨a,b,ha,hab,hb,hd',he⟩ := rational_pair hp fail hK hd
  have ha' := rootLimit_mem.1.trans_lt ha
  obtain ⟨c,hc,h⟩ := large_grids ha' hab hK he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (firstRoot_tendsto.eventually (Iio_mem_nhds ha))
  refine ⟨a,b,ha',hab,hd',c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop N] with m hm hm' n hn
  exact ⟨hN n (hm'.trans hn),hb.trans (lastLimit_lt n),hm n⟩

theorem single_iff_tests
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hK : 0 ≤ K) (hd : 0 < d) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔ Tests K d := by
  constructor
  · intro h a b ha hab _ M
    let m := M+1
    have hm : 0 < m := Nat.succ_pos _
    rcases le_or_gt (a:ℝ) lastLimit with h₁|h₁
    · have hz := limit_interior hp h ha h₁
      have hu := upper_grid ha ha.le le_rfl hm m
      rw [hz,mul_zero,zero_add] at hu
      have nn := mul_nonneg hK (grid_nonneg (ha.trans hab) ha.le m m)
      exact ⟨m,Nat.le_succ M,m,le_rfl,.inr (.inr (by linarith only [nn,hu]))⟩
    · obtain ⟨n,hn,hl⟩ := ((eventually_ge_atTop m).and
        (lastRoot_tendsto.eventually (Iio_mem_nhds (h₁.trans hab)))).exists
      exact ⟨m,Nat.le_succ M,n,hn,.inr (.inl (le_of_lt hl))⟩
  · intro h
    by_contra fail
    obtain ⟨a,b,ha,hab,hd',c,hc,he⟩ := obstruction hp fail hK hd
    obtain ⟨N,hN⟩ := eventually_atTop.1 he
    obtain ⟨m,hm,n,hn,hj⟩ := h a b ha hab hd' N
    obtain ⟨h₁,h₂,h₃⟩ := hN m hm n hn
    rcases hj with hj|hj|hj
    · exact h₁.not_ge hj
    · exact h₂.not_ge hj
    · exact h₃.not_ge (hj.trans (le_add_of_nonneg_right (by positivity)))

end
end Theory.KitaevCut.Boundary
