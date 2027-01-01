import FrontMirrorCopy

/-!
# Reflection exchanges the partial charges and their complements
-/

set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Theory.KitaevCut.FrontMirror
open ReflectCut Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization Prefix
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ}

theorem turn_axis (h : i ≤ n) (x : V n) :
    walsh n (axis x i) = axis (walsh n x) (n-i) := by
  rw [axis,axis,fields,fields,MirrorSite.flip h]

theorem turn_link (h : i < n) (x : V n) :
    walsh n (bridge x i) = bridge (walsh n x) (n-1-i) := by
  unfold bridge
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [walsh,walsh,head_lo,head_hi,wT,wT,Nat.succ_sub_one,Nat.sub_zero,
        mulVec_smul,mulVec_add,last_dup,last_alt]
    | succ i =>
      have a : i < n := by omega
      have b : n+1-1-(i+1) = n-1-i := by omega
      rw [walsh,walsh,step_lo,step_hi,wneg,ih a,ih a,b,mulVec_smul,mulVec_add,
        next_dup (by omega),next_alt (by omega),aneg]

theorem all_part (t : ℝ) (x : V n) :
    part t x n = D t n *ᵥ x + axis x n := by
  have e := rest_end t n
  rw [Prefix.rest] at e
  have f : front t n n = D t n + spin n n := by
    rw [sub_eq_iff_eq_add] at e
    rw [e]
    abel
  rw [part,f,add_mulVec,axis]

theorem turn_part (t : ℝ) (h : i ≤ n) (x : V n) :
    walsh n (part t x i) = D t n *ᵥ walsh n x + back t (walsh n x) (n-i) := by
  induction i with
  | zero =>
    rw [part_start,wscale,turn_axis h,back,Nat.sub_zero,all_part]
    module
  | succ i ih =>
    have e := turn_link h x
    have a : n-1-i < n := by omega
    have b : n-1-i+1 = n-i := by omega
    have c : n-(i+1) = n-1-i := by omega
    rw [split_link t x h,split_link t _ a,wadd,ih (by omega),b,
      show back t x (i+1) = (1+t) • axis x (i+1) - part t x (i+1) from rfl,wsub,wscale,
      turn_axis h,c] at e
    rw [c,back]
    exact (show ∀ v z y w l : V n, (v+y)+(z-w) = l+y → w = v+(z-l) by
      intro v z y w l he
      calc
        w = v+(z-l) - ((v+y)+(z-w)-(l+y)) := by abel
        _ = v+(z-l) := by rw [he,sub_self,sub_zero]) _ _ _ _ _ e

end
end Theory.KitaevCut.FrontMirror
