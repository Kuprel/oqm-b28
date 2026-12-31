import OccupMarked

/-!
# One conditional inequality suffices on a cofinal set of cuts
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Occup
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem after_pos {v : Cube m → ℝ} {u : Cube n → ℝ} (h : After m v n u j)
    (hu : ∀ x, 0 < u x) : ∀ x, 0 < v x := by
  induction n generalizing j with
  | zero => exact (after_nil _ _ _ h).elim
  | succ n ih =>
    cases j with
    | zero =>
      rcases (after_head _ _).mp h with h|h
      · exact ih h (fun x => hu (Sum.inl x))
      cases h
      exact fun x => hu (Sum.inr x)
    | succ j =>
      rcases (after_step _ _ _).mp h with h|h
      · exact ih h (fun x => hu (Sum.inl x))
      exact ih h (fun x => hu (Sum.inr x))

theorem balance_empty (v : Cube 0 → ℝ) :
    balance v = v ⬝ᵥ v := by simp [balance,sector_empty,charge_nil,gap_empty]

theorem cost_obstruction {u : Cube n → ℝ} (ht : 0 < t) (hu : Good (D t n) u 0)
    (hd : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) :
    ∃ k m, 0 < m ∧ m+2*k < n ∧ ∃ v, After m v n u (2*k) ∧ (∀ x, 0 < v x) ∧
      charge m v 0 + (sector m v 0 + sector m v 1)/2 < gap v := by
  obtain ⟨k,_,hk⟩ := bad_pair ht hu hd (m := n) (by omega)
  obtain ⟨m,hm,v,hv,hw⟩ := negative_after hk
  cases m with
  | zero =>
    rw [balance_empty] at hw
    exact (hw.not_ge (dot_self_nonneg _)).elim
  | succ m =>
    refine ⟨k,m+1,by omega,hm,v,hv,after_pos hv (hu.pos (site ht n).neg (site ht n).conn),?_⟩
    unfold balance at hw
    linarith

def Safe (n : ℕ) : Prop :=
  ∀ t ∈ Ioo (firstRoot n) (lastRoot n), ∀ u, Good (D t n) u 0 →
    ∀ k m, 0 < m → m+2*k < n → ∀ v, After m v n u (2*k) →
      gap v ≤ charge m v 0 + (sector m v 0 + sector m v 1)/2

theorem root_direction (h : Safe n) (ht : t ∈ Ioo (firstRoot n) (lastRoot n))
    {u : Cube n → ℝ} (hu : Good (D t n) u 0) :
    0 < u ⬝ᵥ (direction n *ᵥ u) := by
  by_contra! hd
  obtain ⟨k,m,hp,hm,v,hv,_,hh⟩ := cost_obstruction
    (lt_trans (firstRoot_least n).1.1 ht.1) hu hd
  exact hh.not_ge (h _ ht _ hu _ _ hp hm _ hv)

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem single_of_suffix (h : ∀ M, ∃ n ≥ M, Safe n) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_root_direction hp
  intro M
  obtain ⟨n,hm,hn⟩ := h M
  exact ⟨n,hm,fun _ ht _ hu => root_direction hn ht hu⟩

theorem single_of_sectors
    (h : ∀ M : ℕ, ∃ n ≥ M, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
      ∀ u, Good (D t n) u 0 → ∀ k, 2*k < n → 0 ≤ margin u (2*k)) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_root_direction hp
  intro M
  obtain ⟨n,hm,hn⟩ := h M
  refine ⟨n,hm,?_⟩
  intro t ht u hu
  by_contra! hd
  obtain ⟨k,hk,hw⟩ := bad_pair (lt_trans (firstRoot_least n).1.1 ht.1) hu hd
    (m := (n+1)/2) (by omega)
  exact hw.not_ge (hn t ht u hu k (by omega))

end
end Theory.KitaevCut.Occup
