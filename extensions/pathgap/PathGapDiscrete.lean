import PathGapWidth

/-!
# Exact conversion of gaps to natural numbers

A gap has two selected endpoints and no selected index strictly
between. The endpoints may coincide.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.PathGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l rN : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def StepGap (n i j : ℕ) :=
  Selected n i ∧ Selected n j ∧ i ≤ j ∧ ∀ k, Selected n k → k ≤ i ∨ j ≤ k

def diffs (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (steps n+1)).filter (fun g => ∃ i j, StepGap n i j ∧ g = j-i)

theorem in_diffs {g : ℕ} : g ∈ diffs n ↔ ∃ i j, StepGap n i j ∧ g = j-i := by
  classical
  simp only [diffs,Finset.mem_filter,Finset.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨i,j,hij,rfl⟩ := h
  exact Nat.lt_succ_of_le ((Nat.sub_le j i).trans hij.2.1.1)

theorem diffs_nonempty (n : ℕ) : (diffs n).Nonempty := by
  have h := zero_selected n
  exact ⟨0,in_diffs.mpr ⟨0,0,⟨h,h,le_rfl,fun k _ => Or.inr (Nat.zero_le k)⟩,rfl⟩⟩

def largest (n : ℕ) := (diffs n).max' (diffs_nonempty n)

theorem exists_largest (n : ℕ) : ∃ i j, StepGap n i j ∧ largest n = j-i :=
  in_diffs.mp (Finset.max'_mem _ (diffs_nonempty n))

theorem StepGap.le_largest (h : StepGap n i j) : j-i ≤ largest n :=
  Finset.le_max' (diffs n) _ (in_diffs.mpr ⟨i,j,h,rfl⟩)

theorem StepGap.hole (h : StepGap n i j) : Hole (points n) (center n j) (center n i) := by
  refine ⟨⟨j,h.2.1,rfl⟩,⟨i,h.1,rfl⟩,(center_order n).antitone h.2.2.1,?_⟩
  rintro x ⟨k,hk,rfl⟩
  exact (h.2.2.2 k hk).symm.imp (fun h => (center_order n).antitone h)
    (fun h => (center_order n).antitone h)

theorem Hole.indices (h : Hole (points n) a b) :
    ∃ i j, StepGap n i j ∧ a = center n j ∧ b = center n i := by
  rcases h with ⟨⟨j,hj,rfl⟩,⟨i,hi,rfl⟩,hij,h⟩
  refine ⟨i,j,⟨hi,hj,(center_order n).le_iff_ge.mp hij,?_⟩,rfl,rfl⟩
  intro k hk
  exact (h _ ⟨k,hk,rfl⟩).symm.imp (center_order n).le_iff_ge.mp
    (center_order n).le_iff_ge.mp

theorem width_points (n : ℕ) :
    width (points n) = (largest n:ℝ)/(4 * (steps n:ℝ)) := by
  have ht : (0:ℝ) < steps n := by unfold steps; positivity
  apply le_antisymm
  · apply csSup_le ⟨0,zero_size ⟨_,points_half n⟩⟩
    rintro w ⟨a,b,h,rfl⟩
    obtain ⟨i,j,hij,rfl,rfl⟩ := h.indices
    rw [distance_id n hij.2.2.1]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hij.le_largest) (by positivity)
  obtain ⟨i,j,hij,he⟩ := exists_largest n
  rw [he,← distance_id n hij.2.2.1]
  exact hij.hole.le_width (points_domain n)

end
end Theory.KitaevPauli.Ring.PathGap
