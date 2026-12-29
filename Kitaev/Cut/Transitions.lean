import Kitaev.Cut.Extremes

/-!
# Locating every boundary of the zero set

Inside 0 < ε < 1 the finite roots converge to the transition set in
both directions. Every subsequential limit is a transition, and every
transition is approximated by a root at every sufficiently large size.
-/
set_option autoImplicit false
namespace Theory.KitaevCut
open Matrix Filter Set KitaevLimit
open scoped Topology
noncomputable section
variable {a b e : ℝ} {n : ℕ}

/-- A sign change in either direction forces a zero in the closed interval. -/
theorem root_between (ha : 0 < a) (hb : 0 < b) (h : NegativeAt a n) (k : ¬ NegativeAt b n) :
    ∃ z ∈ uIcc a b, (D z n).det = 0 := by
  by_contra! free
  exact k (continue_sign_between ha hb n h fun z hz _ hv =>
    Matrix.eq_zero_of_mulVec_eq_zero (free z hz) hv)

/-- A zero with positive density arbitrarily close, in ε coordinates. -/
def Transition (e : ℝ) : Prop :=
  bulk e = 0 ∧ e ∈ closure {b : ℝ | 0 < bulk b}

theorem transition_of_roots {z : ℕ → ℝ} {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (hz : Tendsto z atTop (𝓝 e))
    (hr : ∀ i, 0 < z i ∧ (D (z i) (m i)).det = 0) : Transition e := by
  refine ⟨bulk_zero_of_roots hm hz hr, mem_closure_of_tendsto hz ?_⟩
  exact Eventually.of_forall fun i => bulk_pos_of_root (hr i).1 (hr i).2

theorem Transition.nearby (h : Transition e) (he : 0 < e) (he' : e < 1)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∃ z, (0 < z ∧ (D z n).det = 0) ∧ dist e z < δ := by
  obtain ⟨b,hb,hclose⟩ := Metric.mem_closure_iff.mp h.2 (min δ (min e (1-e)))
    (lt_min hd (lt_min he (by linarith)))
  rw [Real.dist_eq, lt_min_iff, lt_min_iff] at hclose
  have low : 0 < b := by linarith [(abs_lt.mp hclose.2.1).2]
  have hi : b < 1 := by linarith [(abs_lt.mp hclose.2.2).1]
  filter_upwards [eventually_not_negative low hi hb] with n hn
  obtain ⟨z,hz,root⟩ := root_between he low (negative_of_zero he h.1 n) hn
  refine ⟨z,⟨lt_of_lt_of_le (lt_min he low) hz.1,root⟩,?_⟩
  rw [Real.dist_eq,abs_lt]
  have h1 := abs_lt.mp hclose.1
  rcases le_total e b with le|le
  · rw [uIcc_of_le le] at hz; constructor <;> linarith [hz.1,hz.2]
  · rw [uIcc_of_ge le] at hz; constructor <;> linarith [hz.1,hz.2]

/-- No subsequence is needed to approach any prescribed transition. -/
theorem transition_iff (he : 0 < e) (he' : e < 1) :
    Transition e ↔ ∃ z : ℕ → ℝ, Tendsto z atTop (𝓝 e) ∧
      ∀ n, 0 < z n ∧ (D (z n) n).det = 0 := by
  refine ⟨fun h => ?_, fun ⟨_,hz,hr⟩ => transition_of_roots tendsto_id hz hr⟩
  have near (n : ℕ) : ∃ z ∈ {z : ℝ | 0 < z ∧ (D z n).det = 0},
      ∀ y ∈ {z : ℝ | 0 < z ∧ (D z n).det = 0}, dist e z ≤ dist e y := by
    obtain ⟨z,hz,best⟩ := (positive_roots_compact n).exists_isMinOn ⟨_,(firstRoot_least n).1⟩
      (show ContinuousOn (fun y : ℝ => dist e y) _ from
        (continuous_const.dist continuous_id).continuousOn)
    exact ⟨z,hz,fun y hy => best hy⟩
  choose z hz best using near
  refine ⟨z, Metric.tendsto_nhds.mpr fun δ hd => ?_, hz⟩
  filter_upwards [h.nearby he he' hd] with n hn
  obtain ⟨y,hy,close⟩ := hn
  rw [dist_comm]
  exact (best n y hy).trans_lt close

end
end Theory.KitaevCut

/-!
# Two tests for the single-transition question

The exact test is collapse of the width between the extreme roots.
A sufficient test is at most two distinct roots on an unbounded set of
lengths. A return to positive density would force a third root between
the two extreme ones at every sufficiently large length.
-/
set_option autoImplicit false
namespace Theory.KitaevCut
open Matrix Filter Set KitaevLimit
open scoped Topology
noncomputable section

variable {p : ℝ}

/-- The interval starting at 1/2 cannot be lengthened at its left end.
Any extension contains a finite root, where the bulk density is positive. -/
theorem maximal_zero_interval (hp : 0 < p) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔ 1/(2+rootLimit) ≤ p := by
  refine ⟨fun h => ?_, fun h _ hx => density_zero_root_interval (h.trans hx.1) hx.2⟩
  have a := rootLimit_mem.1
  by_contra! bad
  have lt : rootLimit < (1-2*p)/p := by
    rw [lt_div_iff₀ hp]
    linarith only [(lt_div_iff₀ (by positivity : 0 < 2+rootLimit)).mp bad]
  obtain ⟨n,hn⟩ := (firstRoot_tendsto.eventually (Iio_mem_nhds lt)).exists
  have t := (firstRoot_least n).1
  have pos := t.1
  have small := (lt_div_iff₀ hp).mp (show firstRoot n < (1-2*p)/p from hn)
  have i : 1/(2+firstRoot n) ∈ Icc p (1/2 : ℝ) :=
    ⟨(le_div_iff₀ (by positivity : 0 < 2+firstRoot n)).mpr (by linarith),
      (div_le_iff₀ (by positivity : 0 < 2+firstRoot n)).mpr (by linarith)⟩
  exact (bulk_pos_of_root pos t.2).ne' (h _ i)

theorem single_iff_limits
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔ rootLimit = lastLimit := by
  have a := rootLimit_mem.1
  have b := a.trans rootLimit_le_lastLimit
  have pos : 0 < p := by rw [first_zero_eq hp]; positivity
  rw [maximal_zero_interval pos, first_zero_eq hp]
  constructor
  · intro h
    rw [div_le_div_iff₀ (by positivity : 0 < 2+rootLimit) (by positivity : 0 < 2+lastLimit)] at h
    exact le_antisymm rootLimit_le_lastLimit (by linarith)
  · intro h; rw [h]

theorem single_iff_width
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔
      Tendsto (fun n => lastRoot n - firstRoot n) atTop (𝓝 0) := by
  rw [single_iff_limits hp]
  have lim := lastRoot_tendsto.sub firstRoot_tendsto
  refine ⟨fun eq => ?_, fun h => (sub_eq_zero.mp (tendsto_nhds_unique lim h)).symm⟩
  simpa only [eq,sub_self] using lim

/-- A failure of the interval conjecture forces a root strictly between
the two extremes at every sufficiently large length. The separating
parameter x can be chosen independently of that length. -/
theorem third_root
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ x ∈ Ioo rootLimit lastLimit, 0 < bulk x ∧
      ∀ᶠ n in atTop, firstRoot n < x ∧
        ∃ y ∈ Ico x lastLimit, (D y n).det = 0 ∧ lastLimit < lastRoot n := by
  have ab := rootLimit_le_lastLimit.lt_of_ne (mt (single_iff_limits hp).mpr fail)
  have b := rootLimit_mem.1.trans_lt ab
  have one : lastLimit < 1 :=
    (lastLimit_lt 0).trans_le (root_bounds (lastRoot_greatest 0).1.1 (lastRoot_greatest 0).1.2).2
  obtain ⟨j,hj⟩ := (firstRoot_tendsto.eventually (Iio_mem_nhds ab)).exists
  have lo := rootLimit_lt j
  have hi : firstRoot j < lastLimit := hj
  obtain ⟨pos,root⟩ := (firstRoot_least j).1
  have dense := bulk_pos_of_root pos root
  refine ⟨_,⟨lo,hi⟩,dense,?_⟩
  filter_upwards [eventually_not_negative pos (hi.trans one) dense,
    eventually_gt_atTop j] with n hn nj
  have neg := negative_of_zero b lastLimit_zero n
  obtain ⟨y,hy,hr⟩ := root_between b pos neg hn
  rw [uIcc_of_ge hi.le] at hy
  have lt : y < lastLimit := hy.2.lt_of_ne fun eq => neg.regular (eq ▸ hr)
  exact ⟨firstRoot_strictAnti nj,y,⟨hy.1,lt⟩,hr,lastLimit_lt n⟩

/-- It is enough to rule out three distinct positive roots along a subsequence.
No monotonicity in the coupling or simplicity of the roots is assumed. -/
theorem single_of_at_most_two
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (few : ∀ N : ℕ, ∃ n ≥ N, ∀ a b c : ℝ, 0 < a → a < b → b < c →
      (D a n).det = 0 → (D b n).det = 0 → (D c n).det ≠ 0) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra fail
  obtain ⟨x,_,_,h⟩ := third_root hp fail
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨n,hn,f⟩ := few N
  obtain ⟨lt,y,hy,hr,gt⟩ := hN n hn
  obtain ⟨ha,ra⟩ := (firstRoot_least n).1
  exact f _ _ _ ha (lt.trans_le hy.1) (hy.2.trans gt) ra hr (lastRoot_greatest n).1.2

/-- For any finite size, some later size must have all its positive roots
strictly to the left of the earlier ones. This is equivalent to a single
transition and has no thermodynamic limit in the test itself. -/
theorem single_iff_separation
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔
      ∀ n, ∃ m > n, lastRoot m < firstRoot n := by
  rw [single_iff_limits hp]
  constructor
  · intro eq n
    have h : lastLimit < firstRoot n := eq ▸ rootLimit_lt n
    exact ((eventually_gt_atTop n).and
      (lastRoot_tendsto.eventually (Iio_mem_nhds h))).exists
  · intro sep
    apply le_antisymm rootLimit_le_lastLimit
    apply le_ciInf
    intro n
    obtain ⟨m,_,lt⟩ := sep n
    exact ((lastLimit_lt m).trans lt).le

/-- The strict target needs a fixed margin above 6/47. One root at each
of arbitrarily large sizes suffices, regardless of the other roots. -/
theorem target_iff_roots
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    p < 0.47 ↔ ∃ d : ℝ, 6/47 < d ∧
      ∀ N : ℕ, ∃ n ≥ N, ∃ z ≥ d, (D z n).det = 0 := by
  rw [target_iff hp]
  constructor
  · intro h
    exact ⟨lastLimit,h,fun N =>
      ⟨N,le_rfl,lastRoot N,(lastLimit_lt N).le,(lastRoot_greatest N).1.2⟩⟩
  · rintro ⟨d,hd,h⟩
    apply hd.trans_le
    apply le_ciInf
    intro N
    obtain ⟨n,hn,z,hz,hr⟩ := h N
    exact hz.trans (((lastRoot_greatest n).2 ⟨by linarith,hr⟩).trans
      (lastRoot_strictAnti.antitone hn))

/-- Restrict the count to the unresolved window. The two hypotheses on
the endpoints can be supplied by the upper and lower certificates. -/
theorem single_of_two_in_window
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (lo : 31/500 ≤ rootLimit) (hi : 0.4601 < p)
    (few : ∀ N : ℕ, ∃ n ≥ N, ∀ a b c : ℝ, 31/500 < a → a < b → b < c → c < 798/4601 →
      (D a n).det = 0 → (D b n).det = 0 → (D c n).det ≠ 0) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  have gt := rootLimit_mem.1.trans rootLimit_le_lastLimit
  rw [first_zero_eq hp, lt_div_iff₀ (by positivity : 0 < 2+lastLimit)] at hi
  have up : lastLimit < 798/4601 := by linarith
  obtain ⟨k,hk⟩ := eventually_atTop.1 (lastRoot_tendsto.eventually (Iio_mem_nhds up))
  apply single_of_at_most_two hp
  intro N
  obtain ⟨n,hn,f⟩ := few (max N k)
  obtain ⟨hN,hk'⟩ := max_le_iff.mp hn
  refine ⟨n,hN,?_⟩
  intro a b c ha ab bc ra rb rc
  have h₁ := (firstRoot_least n).2 ⟨ha,ra⟩
  have h₂ := (lastRoot_greatest n).2 ⟨(ha.trans ab).trans bc,rc⟩
  exact f _ _ _ ((lo.trans_lt (rootLimit_lt n)).trans_le h₁) ab bc
    (h₂.trans_lt (hk n hk')) ra rb rc

end
end Theory.KitaevCut
