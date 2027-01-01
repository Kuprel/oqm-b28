import MirrorSiteTest

/-!
# Adjacent slope differences as reflected charge products
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.BondMoment
open ReflectCut OneField Kink Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

def slope (u : V n) (i : ℕ) : ℝ := u ⬝ᵥ (spin n i *ᵥ u)

def link (t : ℝ) (u : V n) (i : ℕ) : ℝ :=
  ((spin n i *ᵥ u) ⬝ᵥ ((D t n * spin n (i+1) + spin n (i+1) * D t n) *ᵥ u)) -
    2 * t * slope u i

def joint (t : ℝ) (u : V n) (i : ℕ) : ℝ :=
  (spin n i *ᵥ u) ⬝ᵥ (D t n *ᵥ (spin n (i+1) *ᵥ u))

theorem joint_rev (ht : 0 < t) {u : V n} (hu : Good (D t n) u s) (hi : i < n) :
    joint t u (n-1-i) = joint t u i := by
  have h : i+1 ≤ n := by omega
  have e : n-1-i+1 = n-i := by omega
  have f : n-(i+1) = n-1-i := by omega
  unfold joint
  rw [← ReflectCut.iso (spin n i *ᵥ u) (D t n *ᵥ (spin n (i+1) *ᵥ u)),
    MirrorSite.flip hi.le,wD,MirrorSite.flip h,fixed ht hu,e,f,
    symm_dot (site ht n).dsym (spin n (n-1-i) *ᵥ u) (spin n (n-i) *ᵥ u),
    dotProduct_comm (D t n *ᵥ (spin n (n-1-i) *ᵥ u))]

theorem joint_zero {u : V n} (hu : Good (D t n) u 0) (i : ℕ) :
    link t u i = joint t u i - 2 * t * slope u i := by
  unfold link joint
  rw [add_mulVec,← mulVec_mulVec,← mulVec_mulVec,hu.eig,zero_smul,mulVec_zero,add_zero]

theorem step (ht : 0 < t) {u : V n} (hu : Good (D t n) u 0) (hi : i < n) :
    2*t * (slope u (i+1) - slope u i) = link t u i - link t u (n-1-i) := by
  have e : n-(i+1) = n-1-i := by omega
  have h : slope u (i+1) = slope u (n-1-i) := by
    rw [← e]
    exact MirrorSite.pair hi ht hu
  rw [joint_zero hu,joint_zero hu,joint_rev ht hu hi,← h]
  ring

end
end Theory.KitaevCut.BondMoment
