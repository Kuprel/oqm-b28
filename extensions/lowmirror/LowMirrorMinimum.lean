import MirrorSiteTest
import HalfChargeTest

/-!
# The most negative site can be placed in the left half
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Theory.KitaevCut.LowMirror
open HalfCharge Turn Matrix Filter Set Join KitaevLimit OneField TiltField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j : ℕ} {t r s p : ℝ} {u v w z : Cube n → ℝ}

def localSlope (u : Cube n → ℝ) (i : ℕ) := u ⬝ᵥ (spin n i *ᵥ u)

theorem symmetric (ht : 0 < t) (hu : Good (D t n) u 0) (hi : i ≤ n) :
    localSlope u i = localSlope u (n-i) := MirrorSite.pair hi ht hu

theorem left_min (ht : 0 < t) (hu : Good (D t n) u 0)
    (hw : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) :
    ∃ i : ℕ, 0 < i ∧ 2*i ≤ n ∧ localSlope u i < 0 ∧
      ∀ j ≤ n, localSlope u i ≤ localSlope u j := by
  obtain ⟨k,_,hn,hk⟩ := OneField.negative ht hu hw
  obtain ⟨j,hj,h⟩ := Finset.exists_min_image (Finset.range (n+1)) (localSlope u)
    (Finset.nonempty_range_iff.mpr (by omega))
  have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hmin (a : ℕ) (ha : a ≤ n) : localSlope u j ≤ localSlope u a :=
    h a (Finset.mem_range.mpr (by omega))
  have hjn : localSlope u j < 0 := (hmin k hn.le).trans_lt hk
  have hp : 0 < j := Nat.pos_of_ne_zero fun e => by
    subst j
    exact hjn.not_ge (OneField.first_pos ht hu).le
  have hl : j < n := hle.lt_of_ne fun e => by
    subst j
    exact hjn.not_ge (OneField.last_nonneg ht hu)
  by_cases q : 2*j ≤ n
  · exact ⟨j,hp,q,hjn,hmin⟩
  · rw [symmetric ht hu hle] at hjn hmin
    exact ⟨n-j,by omega,by omega,hjn,hmin⟩

theorem size_bound {u : Cube (n+1) → ℝ} (ht : 0 < t) (hu : Good (D t (n+1)) u 0)
    (hw : u ⬝ᵥ (direction (n+1) *ᵥ u) ≤ 0)
    (hm : ∀ j ≤ n+1, localSlope u i ≤ localSlope u j) :
    2 * localSlope u 0 + (n:ℝ) * localSlope u i ≤ 0 := by
  have a : ∑ j ∈ Finset.range (n+2), localSlope u j ≤ 0 := by
    unfold localSlope
    rw [← dotProduct_sum,← sum_mulVec,OneField.total]
    exact hw
  have k := symmetric ht hu (le_refl (n+1))
  rw [Nat.sub_self] at k
  rw [Finset.sum_range_succ,Finset.sum_range_succ',k] at a
  have b : ∑ _ ∈ Finset.range n, localSlope u i ≤
      ∑ j ∈ Finset.range n, localSlope u (j+1) :=
    Finset.sum_le_sum fun j hj => hm _ (Nat.succ_le_succ (Finset.mem_range.mp hj).le)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at b
  linarith only [a,b]

end
end Theory.KitaevCut.LowMirror
