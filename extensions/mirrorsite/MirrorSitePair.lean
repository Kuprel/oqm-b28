import MirrorSiteSpin

/-!
# Reflection sends site i to site n minus i
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.MirrorSite
open ReflectCut OneField Kink Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

theorem flip (hn : i ≤ n) (x : V n) :
    walsh n (spin n i *ᵥ x) = spin n (n-i) *ᵥ walsh n x := by
  induction n generalizing i with
  | zero =>
    have h : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    cases i with
    | zero =>
      rw [Nat.sub_zero,OneField.first,OneField.tail,wT]
    | succ i =>
      have hb : i ≤ n := by omega
      rw [walsh,walsh,spin_lo,spin_hi,wneg,ih hb,ih hb,Nat.succ_sub_succ,
        mulVec_smul,mulVec_add,spin_dup (Nat.sub_le n i),spin_alt (Nat.sub_le n i),aneg]

theorem cross (hn : i ≤ n) (x y : V n) :
    x ⬝ᵥ (spin n i *ᵥ y) = walsh n x ⬝ᵥ (spin n (n-i) *ᵥ walsh n y) := by
  rw [← flip hn,ReflectCut.iso]

theorem pair (hn : i ≤ n) (ht : 0 < t) {u : V n} (hu : Good (D t n) u s) :
    u ⬝ᵥ (spin n i *ᵥ u) = u ⬝ᵥ (spin n (n-i) *ᵥ u) := by
  rw [cross hn,fixed ht hu]

theorem last_pos (ht : 0 < t) {u : V n} (hu : Good (D t n) u s) :
    0 < u ⬝ᵥ (spin n n *ᵥ u) := by
  rw [pair (le_refl n) ht hu,Nat.sub_self]
  exact first_pos ht hu

theorem field (t r : ℝ) (hn : i ≤ n) (x : V n) :
    walsh n (changeField t r n i *ᵥ x) = changeField t r n (n-i) *ᵥ walsh n x := by
  rw [changeField,changeField,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,wadd,wscale,wD,flip hn]

theorem field_zero (t r : ℝ) (hn : i ≤ n) (h : (changeField t r n i).det = 0) :
    (changeField t r n (n-i)).det = 0 := by
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨walsh n x,?_,?_⟩
  · intro hz
    have hz' := ReflectCut.iso x x
    rw [hz,zero_dotProduct] at hz'
    exact hx (dotProduct_self_eq_zero.mp hz'.symm)
  · rw [← field t r hn,he]
    simpa using wscale (n := n) 0 x

end
end Theory.KitaevCut.MirrorSite
