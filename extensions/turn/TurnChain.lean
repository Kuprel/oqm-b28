import TurnBoundary

/-!
# A growing sequence of roots inside the two extreme roots
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Turn
open Matrix Filter Set KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q₀ K x y z ε α β : ℝ}

/-- Increasing roots indexed by every length starting at N. -/
structure Chain (N : ℕ) (b : ℝ) (z : ℕ → ℝ) : Prop where
  falls : ∀ j, Falling b (N+j) (z j)
  inside : ∀ j, firstRoot (N+j) < z j ∧ z j < lastRoot (N+j)
  grows : StrictMono z

variable {z₀ : ℕ → ℝ}

theorem exists_chain (h : rootLimit < lastLimit) :
    ∃ N, Chain N lastLimit (fun j => below lastLimit (N+j)) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (falling_tail h lastLimit_zero)
  have key (j : ℕ) := hk (k+1+j) (by omega)
  refine ⟨k+1,key,?_,strictMono_nat_of_lt_succ (fun j => (key j).step (key (j+1)))⟩
  intro j
  have prev := hk (k+j) (by omega)
  have nxt : Falling lastLimit (k+j+1) (below lastLimit (k+j+1)) := hk _ (by omega)
  have h₁ := (firstRoot_least (k+j)).2 ⟨prev.pos,prev.singular⟩
  have h₂ := (firstRoot_strictAnti (Nat.lt_succ_self (k+j))).trans_le h₁
  rw [show k+1+j = k+j+1 by omega]
  exact ⟨h₂.trans (prev.step nxt),nxt.lt.trans (lastLimit_lt _)⟩

theorem Chain.root (h : Chain N b z₀) (j : ℕ) :
    0 < z₀ j ∧ (D (z₀ j) (N+j)).det = 0 := ⟨(h.falls j).pos,(h.falls j).singular⟩

theorem Chain.bounded (h : Chain N b z₀) (j : ℕ) : z₀ j ≤ 1 :=
  (root_bounds (h.root j).1 (h.root j).2).2

theorem Chain.limit (h : Chain N b z₀) :
    ∃ r ≤ b, Transition r ∧ Tendsto z₀ atTop (𝓝 r) ∧ ∀ j, rootLimit < z₀ j ∧ z₀ j < r := by
  have bound : ∀ y ∈ range z₀, y ≤ b := by
    rintro _ ⟨j,rfl⟩
    exact (h.falls j).lt.le
  have hle : BddAbove (range z₀) := ⟨b,bound⟩
  have hz := tendsto_atTop_ciSup h.grows.monotone hle
  have hm : Tendsto (fun j => N+j) atTop atTop :=
    tendsto_atTop_mono (f := fun j => j) (fun j => Nat.le_add_left j N) tendsto_id
  refine ⟨_,ciSup_le (fun j => (h.falls j).lt.le),transition_of_roots hm hz h.root,hz,?_⟩
  intro j
  exact ⟨(rootLimit_lt _).trans (h.inside j).1,
    (h.grows j.lt_succ_self).trans_le (le_ciSup hle (j+1))⟩

theorem Chain.unit_vectors (h : Chain N b z₀) :
    ∃ u : ∀ j, Cube (N+j) → ℝ, ∀ j, Good (D (z₀ j) (N+j)) (u j) 0 ∧
      u j ⬝ᵥ (direction (N+j) *ᵥ u j) ≤ 0 := by
  choose u hu using fun j => (h.falls j).nonpositive
  exact ⟨u,hu⟩

end
end Theory.KitaevCut.Turn
