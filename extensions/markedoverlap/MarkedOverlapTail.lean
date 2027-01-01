import MarkedOverlapBasis

/-!
# Fixing the bits beyond the two marked positions
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.MarkedOverlap
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {u v : V n}
open BondMoment

noncomputable def sample (m : ℕ) : (i : ℕ) → V (m+2+i) → Cube m → ℝ
  | 0, x, z => lo (hi x) z * hi (hi x) z
  | i+1, x, z => sample m i (lo x) z - sample m i (hi x) z

noncomputable def last : (i : ℕ) → V (1+i) → ℝ
  | 0, x => (hi x ())^2
  | i+1, x => last i (lo x) - last i (hi x)

theorem mark_sample (x : V (m+2+i)) :
    mark (m+2+i) x i = 2 * ∑ z, sample m i x z := by
  induction i with
  | zero =>
    rw [mark,Kink.edge_more,dotProduct_comm (hi x ∘ Sum.inr)]
    simp only [sample,lo,hi,dotProduct,two_mul]
  | succ i ih =>
    rw [show mark (m+2+(i+1)) x (i+1) = mark (m+2+i) (lo x) i - mark (m+2+i) (hi x) i from rfl,ih,ih]
    simp only [sample,Finset.sum_sub_distrib,mul_sub]

theorem mark_last (x : V (1+i)) :
    mark (1+i) x i = last i x := by
  induction i with
  | zero => rw [mark,Kink.edge_zero,last,sq]
  | succ i ih => rw [show mark (1+(i+1)) x (i+1) = mark (1+i) (lo x) i - mark (1+i) (hi x) i from rfl,ih,ih,last]

def control (n : ℕ) (u : V n) : Prop :=
  (∀ i m : ℕ, ∀ e : n = m+2+i, ∀ z, 0 ≤ sample m i (e ▸ u) z) ∧
  (∀ i : ℕ, ∀ e : n = 1+i, 0 ≤ last i (e ▸ u))

theorem mark_nonnegative (hc : control n u) (hi : i < n) : 0 ≤ mark n u i := by
  by_cases h : n = 1+i
  · subst n
    rw [mark_last]
    exact hc.2 i rfl
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+2+i := ⟨n-i-2,by omega⟩
  rw [mark_sample]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun z _ => hc.1 i m rfl z)

theorem sum_nonnegative (ha : ∀ i < n, 0 ≤ mark n u i) : 0 ≤ totalMark u :=
  Finset.sum_nonneg fun i h => ha i (Finset.mem_range.mp h)

theorem mark_first {u : V (n+1)} (hu : ∀ z, 0 < u z) : 0 < mark (n+1) u 0 := by
  cases n with
  | zero =>
    rw [mark,Kink.edge_zero]
    exact mul_pos (hu _) (hu _)
  | succ n =>
    rw [mark_sample (m := n) (i := 0)]
    have h : 0 < ∑ z, sample n 0 u z :=
      Finset.sum_pos (fun _ _ => mul_pos (hu _) (hu _)) ⟨vac n,Finset.mem_univ _⟩
    exact mul_pos (by norm_num) h

end
end Theory.KitaevCut.MarkedOverlap
