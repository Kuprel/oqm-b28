import PathGapEdge

/-!
# Convergence of the centers to all zeros

The finite cover follows from the tilted binomial estimate. For the
reverse direction we minimize the density on a compact set separated
from all zeros by a fixed distance.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.PathGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l rN : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def zeros : Set ℝ := {a | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0}

def points (n : ℕ) : Set ℝ := {a | ∃ j, Selected n j ∧ a = center n j}

theorem zeros_compact : IsCompact zeros := by
  refine (isCompact_Icc (a := (0:ℝ)) (b := 1/2)).of_isClosed_subset ?_ (fun _ h => h.1)
  exact isClosed_Icc.isClosed_eq KitaevLimit.density_continuous
    (continuousOn_const (c := (0:ℝ)))

theorem zeros_half : 1/2 ∈ zeros := ⟨by constructor <;> norm_num,density_half⟩

theorem points_half (n : ℕ) : 1/2 ∈ points n :=
  ⟨0,zero_selected n,(center_zero n).symm⟩

theorem points_compact (n : ℕ) : IsCompact (points n) := by
  apply Set.Finite.isCompact
  apply (((indices n).finite_toSet).image (center n)).subset
  rintro a ⟨i,hi,rfl⟩
  exact ⟨i,in_indices.mpr hi,rfl⟩

theorem points_domain (n : ℕ) : points n ⊆ Icc (0:ℝ) (1/2) := by
  rintro a ⟨i,hi,rfl⟩
  exact hi.domain

def Covers (S T : Set ℝ) (ε : ℝ) := ∀ x ∈ S, ∃ y ∈ T, |x-y| < ε

theorem FirstZero.cover_zeros (hp : FirstZero p) (hpos : 0 < p) (he : 0 < ε) :
    ∃ m : ℕ, ∀ n ≥ m, Covers zeros (points n) ε := by
  obtain ⟨m,hm⟩ := uniform_cover he
  refine ⟨m,fun n hn x hx => ?_⟩
  obtain ⟨j,hj,hd⟩ := hm n hn x ⟨hpos.trans_le (hp.2 hx),hx.1.2⟩ hx.2
  exact ⟨center n j,⟨j,hj,rfl⟩,hd⟩

theorem cover_centers (he : 0 < ε) : ∃ m : ℕ, ∀ n ≥ m, Covers (points n) zeros ε := by
  let far := ⋂ y ∈ zeros, {x : ℝ | ε ≤ |x-y|}
  have closed : IsClosed far :=
    isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).abs
  let S := Icc (0:ℝ) (1/2) ∩ far
  have disj (x : ℝ) (hx : x ∈ S) : densityE x ≠ 0 := by
    intro h
    have h' : ε ≤ |x-x| := mem_iInter₂.mp hx.2 x ⟨hx.1,h⟩
    rw [sub_self,abs_zero] at h'
    exact he.not_ge h'
  have avoid : ∃ m : ℕ, ∀ n ≥ m, ∀ i, Selected n i → center n i ∉ S := by
    by_cases hs : S.Nonempty
    · obtain ⟨a,ha,hmin⟩ := (isCompact_Icc.inter_right closed).exists_isMinOn hs
        (KitaevLimit.density_continuous.mono inter_subset_left)
      have hpos : 0 < densityE a := (density_nonneg ha.1).lt_of_ne (disj a ha).symm
      obtain ⟨m,hm⟩ := small_at_centers hpos
      exact ⟨m,fun n hn i hi hc => (hm n hn i hi).not_ge (hmin hc)⟩
    exact ⟨0,fun _ _ _ _ h => hs ⟨_,h⟩⟩
  obtain ⟨m,hm⟩ := avoid
  refine ⟨m,fun n hn => ?_⟩
  rintro x ⟨i,hi,rfl⟩
  by_contra! h
  exact hm n hn i hi ⟨hi.domain,mem_iInter₂.mpr h⟩

end
end Theory.KitaevPauli.Ring.PathGap
