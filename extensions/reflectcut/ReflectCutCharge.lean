import ReflectCutWalsh

/-!
# Reflection commutes with the signed charge and interchanges the two ends
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.ReflectCut
open Kink Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

theorem wT (x : V n) : walsh n (T n *ᵥ x) = L n *ᵥ walsh n x := by
  cases n with
  | zero => rw [T,L,one_mulVec,one_mulVec]
  | succ n =>
    rw [walsh,walsh,Tlo,Thi,mulVec_smul,mulVec_add,Lalt,add_comm (dup n _)]
    rfl

theorem wL (x : V n) : walsh n (L n *ᵥ x) = T n *ᵥ walsh n x := by
  induction n with
  | zero => rw [T,L,one_mulVec,one_mulVec]
  | succ n ih =>
    rw [walsh,walsh,Llo,Lhi,mulVec_smul,mulVec_add,Tdup,Talt,wneg,aneg,ih,ih]

theorem wD (t : ℝ) (x : V n) : walsh n (D t n *ᵥ x) = D t n *ᵥ walsh n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walsh,walsh,Dlo,Dhi,mulVec_smul,mulVec_add,Ddup,Dalt]
    simp only [wsub,wadd,wscale,ih,wT,dadd,dscale,asub,aadd,ascale]
    module

theorem Lvac (x : V n) : (L n *ᵥ x) (vac n) = x (vac n) := by
  induction n with
  | zero => rw [L,one_mulVec]
  | succ n ih =>
    change lo (L (n+1) *ᵥ x) (vac n) = lo x (vac n)
    rw [Llo,ih]

theorem dvac (x : V n) : dup n x (vac (n+1)) = x (vac n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (lo x)

theorem avac (x : V n) : alt x (vac (n+1)) = x (vac n) := by
  rw [alt,Lvac,dvac]

theorem vacuum (x : V n) : walsh n x (vac n) = f^n * (∑ z, x z) := by
  induction n with
  | zero =>
    have h : (∑ z : Cube 0, x z) = x () := Fintype.sum_unique (fun z : Unit => x z)
    rw [h,pow_zero,one_mul]
    rfl
  | succ n ih =>
    rw [walsh,Pi.smul_apply,Pi.add_apply,dvac,avac,smul_eq_mul,ih,ih,pow_succ]
    have h : ∑ z, x z = (∑ z, lo x z) + (∑ z, hi x z) := Fintype.sum_sum_type x
    rw [h]
    ring

end
end Theory.KitaevCut.ReflectCut
