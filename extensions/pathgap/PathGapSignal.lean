import PathGapDiscrete
import Kitaev.Cut.Extremes

/-!
# Measuring a possible return to positive density

The normalized largest gap has a limit even without assuming that
the zero set is an interval.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.PathGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l rN : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

open Filter

theorem zeros_domain : zeros ⊆ Icc (0:ℝ) (1/2) := fun _ h => h.1

theorem FirstZero.pos (hp : FirstZero p) : 0 < p := by
  apply hp.1.1.1.lt_of_ne
  intro h
  have h0 := hp.1.2
  rw [← h,KitaevLimit.density_origin] at h0
  norm_num at h0

theorem first_exists : ∃ p : ℝ, FirstZero p := by
  obtain ⟨p,hp,_⟩ := KitaevLimit.least_zero
  exact ⟨p,hp⟩

theorem width_limit :
    Tendsto (fun n => (largest n:ℝ)/(4 * (steps n:ℝ))) atTop (nhds (width zeros)) := by
  obtain ⟨p,hp⟩ := first_exists
  have hnz : zeros.Nonempty := ⟨_,zeros_half⟩
  apply Metric.tendsto_atTop.mpr
  intro ε he
  have ht : 0 < ε/3 := by positivity
  obtain ⟨m,hm⟩ := hp.cover_zeros hp.pos ht
  obtain ⟨k,hk⟩ := cover_centers ht
  refine ⟨max m k,fun n hn => ?_⟩
  have h₁ := hm n ((le_max_left _ _).trans hn)
  have h₂ := hk n ((le_max_right _ _).trans hn)
  have hnp : (points n).Nonempty := ⟨_,points_half n⟩
  have up := width_transfer hnp hnz zeros_compact zeros_domain h₂ h₁
  have lo := width_transfer hnz hnp (points_compact n) (points_domain n) h₁ h₂
  rw [Real.dist_eq,← width_points,abs_lt]
  constructor <;> linarith

theorem Interval.no_gap (h : Interval p) (hp : FirstZero p) : width zeros = 0 := by
  have hnz : zeros.Nonempty := ⟨_,zeros_half⟩
  refine le_antisymm (csSup_le ⟨0,zero_size hnz⟩ ?_) (width_nonneg hnz zeros_domain)
  rintro w ⟨a,b,hole,rfl⟩
  have ha : p ≤ a := hp.2 hole.1
  have hb := (zeros_domain hole.2.1).2
  have hh := hole.2.2.1
  have hm : (a+b)/2 ∈ zeros :=
    ⟨⟨by linarith [hp.pos],by linarith⟩,h _ ⟨by linarith,by linarith⟩⟩
  rcases hole.2.2.2 _ hm with h|h <;> linarith

theorem interval_of_width (hp : FirstZero p) (h : width zeros = 0) : Interval p := by
  intro a ha
  by_contra hc
  have hx : a ∉ zeros := fun hx => hc hx.2
  have hnz : zeros.Nonempty := ⟨_,zeros_half⟩
  have hd := (Metric.infDist_pos_iff_notMem_closure hnz).mp
    (show a ∉ closure zeros by rwa [zeros_compact.isClosed.closure_eq])
  let δ := Metric.infDist a zeros
  have away (x : ℝ) (hx : x ∈ zeros) : x ≤ a-δ ∨ a+δ ≤ x := by
    have hl : δ ≤ dist a x := Metric.infDist_le_dist_of_mem hx
    rw [Real.dist_eq,le_abs] at hl
    rcases hl with h|h
    · exact Or.inl (by linarith)
    exact Or.inr (by linarith)
  change 0 < δ at hd
  have h1 : p ≤ a-δ := (away p hp.1).resolve_right (by linarith [ha.1])
  have h2 : a+δ ≤ 1/2 := (away _ zeros_half).resolve_left (by linarith [ha.2])
  obtain ⟨u,v,hh,hu,hv⟩ := bridge_hole zeros_compact hp.1 zeros_half h1 h2
    (by linarith) away
  linarith [hh.le_width zeros_domain]

theorem FirstZero.width_iff (hp : FirstZero p) : width zeros = 0 ↔ Interval p :=
  ⟨interval_of_width hp,fun h => h.no_gap hp⟩

end
end Theory.KitaevPauli.Ring.PathGap
