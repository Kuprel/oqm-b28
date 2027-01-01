import OddsInside

/-!
# Reading two integers from one row of walk counts
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Odds
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band Moving
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

instance (k i : ℕ) : Decidable (inspected k i) := by unfold inspected; infer_instance

def high (n k : ℕ) :=
  (Finset.range (k+1)).filter fun i => inspected k i ∧ nextHome n k i ≤ initial n k i

def low (n k : ℕ) :=
  (Finset.range (k+1)).filter fun i => inspected k i ∧ initial n k i ≤ nextHome n k i

def left (n k : ℕ) := if h : (high n k).Nonempty then (high n k).min' h else 0
def right (n k : ℕ) := if h : (low n k).Nonempty then (low n k).max' h else 0

theorem at_high : i ∈ high n k ↔ inspected k i ∧ nextHome n k i ≤ initial n k i := by
  rw [high,Finset.mem_filter,Finset.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have := h.1.2
  omega

theorem at_low : i ∈ low n k ↔ inspected k i ∧ initial n k i ≤ nextHome n k i := by
  rw [low,Finset.mem_filter,Finset.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have := h.1.2
  omega

theorem selected (h : Inside a b n k) :
    left n k ∈ high n k ∧ right n k ∈ low n k ∧
    share k (left n k) < a ∧ b < share k (right n k) := by
  obtain ⟨⟨i,hi,hi',hi''⟩,j,hj,hj',hj''⟩ := h
  have hl : i ∈ high n k := at_high.mpr ⟨hi,hi''.le⟩
  have hr : j ∈ low n k := at_low.mpr ⟨hj,hj''.le⟩
  have hl' : (high n k).Nonempty := ⟨i,hl⟩
  have hr' : (low n k).Nonempty := ⟨j,hr⟩
  rw [left,dite_eq_left hl',right,dite_eq_left hr']
  refine ⟨Finset.min'_mem _ _,Finset.max'_mem _ _,lt_of_le_of_lt ?_ hi',
    lt_of_lt_of_le hj' ?_⟩
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.min'_le _ i hl))
      (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.le_max' _ j hr))
    (Nat.cast_nonneg _)

theorem located (h : Inside x y n k) (g : Outside a b n k) :
    a < share k (left n k) ∧ share k (left n k) < x ∧
    y < share k (right n k) ∧ share k (right n k) < b := by
  obtain ⟨hl,hr,h1,h2⟩ := selected h
  obtain ⟨h3,h4⟩ := at_high.mp hl
  obtain ⟨h5,h6⟩ := at_low.mp hr
  exact ⟨lt_of_not_ge fun hh => h4.not_gt ((g _ h3).1 hh),h1,h2,
    lt_of_not_ge fun hh => h6.not_gt ((g _ h5).2 hh)⟩

end
end Theory.KitaevCut.Odds
