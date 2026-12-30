import RenewalTransferData

/-!
# A stored energy on the full binary tree

A local inequality summed over levels controls the norm of the output.
The stored energy may have either sign. Only its value at the root and
its sign after all input and delay coordinates vanish are used.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Tree
open Lengths Finset
noncomputable section

def flux (Z : Series) (w : Word) := Z (false::w) + Z (true::w) - Z w

theorem next_level (Z : Series) (n : ℕ) :
    ∑ w ∈ level (n+1), Z w =
    ∑ w ∈ level n, Z (false::w) + ∑ w ∈ level n, Z (true::w) := by
  rw [Storage.sum_level, Storage.sum_level (fun w => Z (false::w)),
    Storage.sum_level (fun w => Z (true::w))]
  change (∑ v : Cube n ⊕ Cube n, Z (word (n+1) v)) = _
  rw [Fintype.sum_sum_type]
  rfl

theorem telescope (Z : Series) (n : ℕ) :
    ∑ w ∈ levels (range n), flux Z w = ∑ w ∈ level n, Z w - Z [] := by
  rw [levels, sum_biUnion (levels_disjoint _)]
  induction n with
  | zero =>
    rw [sum_range_zero, Storage.sum_level]
    change 0 = (∑ _ : Unit, Z []) - Z []
    simp
  | succ n ih =>
    rw [sum_range_succ, ih, next_level, flux_sum]
    abel
where
  flux_sum (n : ℕ) : ∑ w ∈ level n, flux Z w =
      (∑ w ∈ level n, Z (false::w)) + (∑ w ∈ level n, Z (true::w)) -
      ∑ w ∈ level n, Z w := by simp only [flux, sum_sub_distrib, sum_add_distrib]

theorem bound {r d c : ℝ} {u v Z : Series} {k : ℕ}
    (hd : 0 ≤ d) (hu : AtMost r c u)
    (h0 : Z [] ≤ 0) (ht : ∀ w : Word, k < w.length → 0 ≤ Z w)
    (hs : ∀ w : Word, v w ^ 2 + r^2*(Z (false::w)+Z (true::w)) - Z w ≤ d^2 * u w ^ 2) :
    AtMost r (d*c) v := by
  let S : Series := fun w => (r^w.length)^2 * Z w
  have step (w : Word) : point r v w + flux S w ≤ d^2 * point r u w := by
    have h := mul_le_mul_of_nonneg_left (hs w) (sq_nonneg (r^w.length))
    simp only [point, flux, S, List.length_cons, pow_succ]
    linarith
  refine AtMost.of_words (mul_nonneg hd hu.nonneg) fun W => ?_
  let n := W.sup List.length + k + 1
  let B := levels (range n)
  have sub : W ⊆ B := by
    intro w hw
    apply mem_levels.mpr
    rw [mem_range]
    have := Finset.le_sup (f := List.length) hw
    unfold n
    omega
  have hS : 0 ≤ ∑ w ∈ B, flux S w := by
    rw [show B = levels (range n) by rfl, telescope]
    apply sub_nonneg.mpr
    have hS0 : S [] ≤ 0 := by simpa [S] using h0
    apply hS0.trans
    refine sum_nonneg fun w hw => mul_nonneg (sq_nonneg _) (ht w ?_)
    rw [mem_level.mp hw]
    unfold n
    omega
  have h := Finset.sum_le_sum (s := B) (fun w _ => step w)
  rw [sum_add_distrib, ← Finset.mul_sum] at h
  rw [mul_pow]
  exact (sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => point_nonneg r v w)).trans
    ((le_add_of_nonneg_right hS).trans (h.trans (mul_le_mul_of_nonneg_left (hu.words B)
      (sq_nonneg _))))

end
end Theory.KitaevCut.Renewal.Tree
