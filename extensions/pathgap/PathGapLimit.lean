import PathGapSteps

/-!
# A characterization of an interval of zeros by shrinking gaps

Each test in the conclusion is a finite comparison of natural numbers.
The logical quantifiers distinguish the theorem from a finite check.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.PathGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l rN : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def FirstZero (p : ℝ) : Prop :=
  IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p

def Interval (p : ℝ) : Prop := ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0

theorem Shrink.interval (h : Shrink) (hp : FirstZero p) (hpos : 0 < p) : Interval p := by
  intro a ha
  rcases ha.1.eq_or_lt with eq|ht
  · exact eq ▸ hp.1.2
  apply zero_of_approximation ⟨(hpos.trans ht).le,ha.2⟩
  intro ε he m
  obtain ⟨k,hk⟩ := eventually_near (show p ∈ Ioc (0:ℝ) (1/2) from ⟨hpos,hp.1.1.2⟩)
    hp.1.2 (sub_pos.mpr ht)
  obtain ⟨n,hn,hc⟩ := h.close he (max k m)
  obtain ⟨j,hj,hd⟩ := hk n ((le_max_left _ _).trans hn)
  have hle : center n j ≤ a := by linarith [(abs_lt.mp hd).1]
  obtain ⟨i,hi,hle',hi'⟩ := hc.fill he ha.2 hj hle
  refine ⟨n,(le_max_right _ _).trans hn,i,hi,?_⟩
  rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle')]

theorem FirstZero.lower (hp : FirstZero p) (he : 0 < ε) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ j, Selected n j → p-ε < center n j := by
  by_cases ha : p-ε < 1/4
  · exact ⟨0,fun _ _ _ hj => ha.trans_le (center_mem hj.1).1⟩
  have hi : Icc (1/4:ℝ) (p-ε) ⊆ Icc 0 (1/2) :=
    Icc_subset_Icc (by norm_num) (by linarith [hp.1.1.2])
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (le_of_not_gt ha)) (KitaevLimit.density_continuous.mono hi)
  have hd : 0 < densityE x := by
    apply lt_of_le_of_ne (density_nonneg (hi hx))
    intro h
    have hle : p ≤ x := hp.2 ⟨hi hx,h.symm⟩
    linarith [hx.2]
  obtain ⟨m,hm⟩ := small_at_centers hd
  refine ⟨m,fun n hn j hj => ?_⟩
  by_contra! hl
  have hle : densityE x ≤ densityE (center n j) := hmin ⟨(center_mem hj.1).1,hl⟩
  exact (hm n hn j hj).not_ge hle

theorem uniform_cover (he : 0 < ε) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ a ∈ Ioc (0:ℝ) (1/2), densityE a = 0 →
      ∃ i, Selected n i ∧ |a-center n i| < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (3/(16*ε^2))
  refine ⟨m,fun n hn a ha hz => ?_⟩
  obtain ⟨i,hi,h⟩ := cover ha hz n
  have hl : (m:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (show m ≤ n+3 by omega)
  have hh := (div_lt_iff₀ (by positivity : 0 < 16*ε^2)).mp (hm.trans_le hl)
  refine ⟨i,hi,?_⟩
  apply (sq_lt_sq₀ (abs_nonneg _) he.le).mp
  rw [sq_abs]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 16*((n+3:ℕ):ℝ))
  linarith only [h,hh]

theorem Interval.close (h : Interval p) (hp : FirstZero p) (he : 0 < ε) :
    ∃ m : ℕ, ∀ n ≥ m, Close n ε := by
  obtain ⟨r,hr⟩ := hp.lower (show 0 < ε/2 by positivity)
  obtain ⟨s,hs⟩ := uniform_cover (show 0 < ε/2 by positivity)
  refine ⟨max r s,fun n hn j hj hj0 => ?_⟩
  by_cases hb : 1/2 - center n j < ε
  · exact ⟨0,hj0,zero_selected n,by rwa [center_zero]⟩
  let a := center n j + ε/2
  have hx := hr n ((le_max_left r s).trans hn) j hj
  have ha : a ∈ Icc p (1/2) := ⟨by unfold a; linarith,by unfold a; linarith⟩
  have ht : 0 < a := by unfold a; linarith [hj.domain.1]
  obtain ⟨i,hi,hd⟩ := hs n ((le_max_right r s).trans hn) a ⟨ht,ha.2⟩ (h a ha)
  obtain ⟨h1,h2⟩ := abs_lt.mp hd
  unfold a at h1 h2
  exact ⟨i,(center_order n).lt_iff_gt.mp (by linarith),hi,by linarith⟩

theorem Interval.shrink (h : Interval p) (hp : FirstZero p) : EventuallyShrink := by
  intro d hd
  obtain ⟨m,hm⟩ := h.close hp (show 0 < (1:ℝ)/d by positivity)
  exact ⟨m,fun n hn => (gaps_iff hd n).mpr (hm n hn)⟩

theorem interval_iff_shrink (hp : FirstZero p) (hpos : 0 < p) : Interval p ↔ Shrink :=
  ⟨fun h => (h.shrink hp).shrink,fun h => h.interval hp hpos⟩

theorem interval_iff_eventually (hp : FirstZero p) (hpos : 0 < p) :
    Interval p ↔ EventuallyShrink :=
  ⟨fun h => h.shrink hp,fun h => h.shrink.interval hp hpos⟩

end
end Theory.KitaevPauli.Ring.PathGap
