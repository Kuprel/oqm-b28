import WalshMajorize

/-!
# Dimension independent bounds for the individual terms of the mixed derivative
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Walsh
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def reference (u : Vec n) (v : Vec (n+1)) := u ⬝ᵥ kept v

variable {u x y : Vec n} {v : Vec (n+1)}

theorem reference_pos (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u s) (hv : Good (D r (n+1)) v a) :
    0 < reference u v := by
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  exact mul_pos (hu.pos (site ht n).neg (site ht n).conn i)
    (hv.pos (site hr (n+1)).neg (site hr (n+1)).conn (Sum.inl i))

theorem summand_le (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u s) (hv : Good (D r (n+1)) v a) (i : ℕ) :
    |FarSign.summand i u v| ≤ reference u v :=
  signed_bound ht hu (fun j => hv.nonneg (Sum.inl j)) (kept_below hr hv) i

theorem mixed_le (ht : 0 < t) (hu : Good (D t n) u s) (hx : ∀ j, 0 ≤ x j) (h : Below x y) :
    |(direction n *ᵥ u) ⬝ᵥ x| ≤ (n+1:ℝ)*(u ⬝ᵥ y) := by
  have hh := FarSign.decomposition u (pair x x)
  rw [keep_pair] at hh
  rw [hh]
  calc
    _ ≤ ∑ i ∈ range (n+1), |FarSign.summand i u (pair x x)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range (n+1), u ⬝ᵥ y := sum_le_sum fun i _ => signed_bound ht hu hx h i
    _ = _ := by simp

theorem mixed_kept (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u s) (hv : Good (D r (n+1)) v a) :
    |(direction n *ᵥ u) ⬝ᵥ kept v| ≤ (n+1:ℝ)*reference u v :=
  mixed_le ht hu (fun j => hv.nonneg (Sum.inl j)) (kept_below hr hv)

theorem mixed_added (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u s) (hv : Good (D r (n+1)) v a) :
    |(direction n *ᵥ u) ⬝ᵥ (T n *ᵥ added v)| ≤ (n+1:ℝ)*reference u v := by
  apply mixed_le ht hu _ (added_below hr hv).head
  exact fun i => sum_nonneg fun j _ =>
    mul_nonneg ((site ht n).tpos i j) (hv.nonneg (Sum.inr j))

theorem relative_bound (ht : 0 < t) (htr : t < r) (hr : r ≤ 1)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0) :
    r^2 * boundary u v ≤ 6*((r-t)*((n:ℝ)+1)*reference u v) := by
  have h₁ := (abs_le.mp (mixed_kept ht (ht.trans htr) hu hv)).1
  have h₂ := (abs_le.mp (mixed_added ht (ht.trans htr) hu hv)).1
  have hm := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr htr.le)
  have hn := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr htr.le)
  unfold boundary
  apply scalar_bound (ht.trans htr) hr (added_pos ht (ht.trans htr) hu hv).le (j_nonneg ht hu hv)
  · linarith only [hm,gap_pair ht hu hv]
  · linarith only [hn,t_pair ht (ht.trans htr) hu hv]

end
end Theory.KitaevCut.Walsh
