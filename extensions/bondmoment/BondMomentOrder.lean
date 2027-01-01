import BondMomentSum

/-!
# A decline on the left half is necessary for a nonpositive derivative
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.BondMoment
open ReflectCut OneField Kink Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

theorem lower_half (ht : 0 < t) {u : V n} (hu : Good (D t n) u 0)
    (h : ∀ j : ℕ, 2*j < n → bond n u (n-1-j) ≤ bond n u j) (hn : 2*i ≤ n) :
    slope u 0 ≤ slope u i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have a := difference ht hu (show i < n by omega)
    have b := h i (by omega)
    refine le_trans (ih (by omega)) (sub_nonneg.mp ?_)
    exact nonneg_of_mul_nonneg_right (a.symm ▸ mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (sub_nonneg.mpr b)) ht

theorem loss (ht : 0 < t) {u : V n} (hu : Good (D t n) u 0)
    (h : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) :
    ∃ j : ℕ, 2*j < n ∧ bond n u j < bond n u (n-1-j) := by
  by_contra! no
  obtain ⟨i,_,hi,hn⟩ := OneField.negative ht hu h
  have hz : 0 < slope u 0 := OneField.first_pos ht hu
  have e : slope u i = slope u (n-i) := MirrorSite.pair hi.le ht hu
  change slope u i < 0 at hn
  by_cases b : 2*i ≤ n
  · exact hn.not_ge (hz.le.trans (lower_half ht hu no b))
  · rw [e] at hn
    exact hn.not_ge (hz.le.trans (lower_half ht hu no (by omega)))

theorem agree (ht : 0 < t) {u : V n} (hu : Good (D t n) u 0) :
    core u - 3 * blocks adjacent n u + blocks distant n u =
      ((n:ℝ)+1) * t * slope u 0 + 2 * moment u := by
  rw [← value ht hu,Kink.root ht hu]

end
end Theory.KitaevCut.BondMoment
