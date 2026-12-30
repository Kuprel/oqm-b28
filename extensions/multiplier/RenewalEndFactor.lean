import RenewalCrossSign

/-!
# The finite-rank identity and the overlap estimate

It suffices to check the two Gram bounds and the gain inequality
for the rectangular block. No overlap identity on arbitrary short
inputs is needed.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Model
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {r e : ℝ} {u v W V : Series} {n : ℕ} {c : Row} {m : Model I J}

set_option maxHeartbeats 600000 in
theorem Valid.rank_pair (h : m.Valid c) (hu : Stops n u) (hv : Stops n v) (hs : Step u)
    (hr : 1 < r) :
    pair r v (m.difference r u) =
      pair r v (build (m.cols r (-1)) (m.rectangular *ᵥ takeInner r (m.cols r 1) u)) := by
  have hr0 : r ≠ 0 := by linarith
  let p := m.data.a.col true
  let q := m.data.b.col false
  have hz (x y : I × J) (hy : ¬m.retained 1 y) : patch n r p q u v x y = 0 := by
    unfold patch p q
    rw [h.support hs r n y hy]
    simp
  rw [h.pair_error hu hv hs hr,pair_through hv,
    sum_select (m.retained (-1))]
  · apply Finset.sum_congr rfl
    intro x _
    rw [sum_select (m.retained 1)]
    · apply Finset.sum_congr rfl
      intro y _
      simp only [cols,covector_inner hv hr0,covector_inner hu hr0,rectangular,
        Matrix.submatrix_apply,patch]
    · intro y hy
      rw [hz _ y hy]
      simp
  · intro x hx
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : m.retained 1 y
    · rw [h.supported x y hy hx]
      simp
    · rw [hz _ y hy]
      simp

theorem Valid.factor (h : m.Valid c) (hu : Stops n u) (hs : Step u) (hr : 1 < r) :
    m.difference r u =
      build (m.cols r (-1)) (m.rectangular *ᵥ takeInner r (m.cols r 1) u) := by
  apply by_pair (r := r) (by linarith) n
  intro k v hk hv
  exact h.rank_pair (hu.increase hk) hv hs hr

structure GramTests (m : Model I J) (r d : ℝ) : Prop where
  nonneg : 0 ≤ d
  matrices : ∃ (E : Matrix (m.Slot 1) (m.Slot 1) ℝ)
    (F : Matrix (m.Slot (-1)) (m.Slot (-1)) ℝ),
    E.PosDef ∧ Covers r (m.cols r 1) E ∧ Covers r (m.cols r (-1)) F ∧
      (d ^ 2 • E - pull (m.rectangular * E) F).PosSemidef

theorem Valid.error (h : m.Valid c) (hr : 1 < r) (hg : m.GramTests r c.d) :
    LinkError r c.d (m.action r) (m.right r) (m.left r) := by
  have hc (s : ℝ) (i : m.Slot s) : Weighted r (m.cols r s i) :=
    covector_weight (h.leftStable.margin true) (h.rightStable.margin false)
      (by linarith) i.val
  obtain ⟨E,F,he,hp,hq,ht⟩ := hg.matrices
  refine ⟨m.Slot 1,m.Slot (-1),inferInstance,inferInstance,m.cols r 1,m.cols r (-1),
    E,F,m.rectangular,⟨hg.nonneg,hc 1,hc (-1),he,hp,hq,ht⟩,?_⟩
  intro j u hu hs
  exact h.factor (n := depth j) hu hs hr

theorem Valid.local_test (h : m.Valid c) (hr : 1 < r) (hg : m.GramTests r c.d)
    (hd : Tree.Difference e r c.K W V) (hs : m.Split e r c V) :
    AtRadius e r W c (m.action r) (m.right r) :=
  h.endpoint (by linarith) hd (h.error hr hg) hs

end
end Theory.KitaevCut.Renewal.Ends.Model
