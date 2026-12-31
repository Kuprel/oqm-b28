import PathGapScope

/-!
# The largest gap of a compact subset of the coupling interval

Including degenerate gaps gives width zero for a singleton. Under a
two-sided ε-approximation, each nontrivial gap loses at most 2ε.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.PathGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l rN : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

variable {S T : Set ℝ}

def Hole (S : Set ℝ) (a b : ℝ) :=
  a ∈ S ∧ b ∈ S ∧ a ≤ b ∧ ∀ x ∈ S, x ≤ a ∨ b ≤ x

def sizes (S : Set ℝ) : Set ℝ := {w | ∃ a b, Hole S a b ∧ w = b-a}

def width (S : Set ℝ) := sSup (sizes S)

theorem zero_size (hs : S.Nonempty) : 0 ∈ sizes S := by
  obtain ⟨a,ha⟩ := hs
  exact ⟨a,a,⟨ha,ha,le_rfl,fun _ _ => le_total _ _⟩,(sub_self a).symm⟩

theorem size_bdd (hs : S ⊆ Icc (0:ℝ) (1/2)) : BddAbove (sizes S) := by
  use 1/2
  rintro w ⟨a,b,h,rfl⟩
  exact (sub_le_self b (hs h.1).1).trans (hs h.2.1).2

theorem width_nonneg (hs : S.Nonempty) (h : S ⊆ Icc (0:ℝ) (1/2)) : 0 ≤ width S :=
  le_csSup (size_bdd h) (zero_size hs)

theorem Hole.le_width (hh : Hole S a b) (hs : S ⊆ Icc (0:ℝ) (1/2)) : b-a ≤ width S :=
  le_csSup (size_bdd hs) ⟨a,b,hh,rfl⟩

theorem bridge_hole (hc : IsCompact S) (ha : a ∈ S) (hb : b ∈ S)
    (hx : a ≤ x) (hy : y ≤ b) (hlt : x < y)
    (h : ∀ z ∈ S, z ≤ x ∨ y ≤ z) :
    ∃ u v, Hole S u v ∧ u ≤ x ∧ y ≤ v := by
  obtain ⟨u,hu⟩ := (hc.inter_right isClosed_Iic).exists_isGreatest ⟨a,ha,hx⟩
  obtain ⟨v,hv⟩ := (hc.inter_right isClosed_Ici).exists_isLeast ⟨b,hb,hy⟩
  refine ⟨u,v,⟨hu.1.1,hv.1.1,hu.1.2.trans (hlt.le.trans hv.1.2),?_⟩,hu.1.2,hv.1.2⟩
  intro z hz
  rcases h z hz with hx'|hy'
  · exact Or.inl (hu.2 ⟨hz,hx'⟩)
  exact Or.inr (hv.2 ⟨hz,hy'⟩)

theorem width_transfer (hS : S.Nonempty) (hT : T.Nonempty)
    (hc : IsCompact T) (hd : T ⊆ Icc (0:ℝ) (1/2))
    (hst : Covers S T ε) (hts : Covers T S ε) :
    width S ≤ width T + 2*ε := by
  apply csSup_le ⟨0,zero_size hS⟩
  rintro w ⟨a,b,hab,rfl⟩
  by_cases hl : a+ε < b-ε
  · obtain ⟨u,hu,hu'⟩ := hst a hab.1
    obtain ⟨v,hv,hv'⟩ := hst b hab.2.1
    have h (z : ℝ) (hz : z ∈ T) : z ≤ a+ε ∨ b-ε ≤ z := by
      obtain ⟨x,hx,hx'⟩ := hts z hz
      rcases hab.2.2.2 x hx with h|h
      · exact Or.inl (by linarith only [h,(abs_lt.mp hx').2])
      exact Or.inr (by linarith only [h,(abs_lt.mp hx').1])
    obtain ⟨i,j,hij,hi,hj⟩ := bridge_hole hc hu hv
      (by linarith only [(abs_lt.mp hu').1]) (by linarith only [(abs_lt.mp hv').2]) hl h
    linarith only [hi,hj,hij.le_width hd]
  linarith only [hl,width_nonneg hT hd]

end
end Theory.KitaevPauli.Ring.PathGap
