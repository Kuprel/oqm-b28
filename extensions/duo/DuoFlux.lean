import DuoSkew

/-!
# The current is the difference between the two directed steps
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Duo
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Qubit (σz)

def current (v : Config n → ℝ) (w : Config n) : ℝ :=
  ∑ i : Fin (n+3), z (w.1 (i+1)) * v (turn i w)

theorem flux_site [NeZero N] (i : Fin N) :
    onSite i σz * (b i * b (i+1)) = bondReflection i := by
  rw [← mul_assoc,← skew_site,smul_mul_assoc,cb_anti,smul_neg,← neg_smul,bondReflection]
  split
  · rename_i hi
    have h : i+1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,hi,Nat.mod_self,Fin.val_zero]
    rw [h,closing_sign i hi]
  exact bond_sign i (by omega)

theorem flux_action (v : Config n → ℝ) (w : Config n) (i : Fin (n+3)) :
    (gauge w.1 : ℂ) * ((b (i+1) * b (i+1+1)) *ᵥ dress v) w.1 =
      ((z (w.1 (i+1)) * v (turn i w) : ℝ) : ℂ) := by
  have h := bond_action (i+1) (dress v) w.2
  rw [← flux_site,← mulVec_mulVec,z_action,mul_left_comm] at h
  change _ = (gauge (turn i w).1 : ℂ) * dress v (turn i w).1 at h
  rw [dress_sign] at h
  rw [Complex.ofReal_mul,← h,← mul_assoc,← Complex.ofReal_mul,z_sq,Complex.ofReal_one,one_mul]

theorem flux_row (v : Config n → ℝ) (w : Config n) :
    (gauge w.1 : ℂ) * (flux (n+3) *ᵥ dress v) w.1 = (current v w : ℂ) := by
  have e : flux (n+3) = ∑ i : Fin (n+3), b (i+1) * b (i+1+1) :=
    Fintype.sum_equiv (Equiv.addRight (1:Fin (n+3))).symm _ _ fun i => by simp
  rw [e,sum_mulVec,Finset.sum_apply,Finset.mul_sum,current,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => flux_action v w i

theorem flux_dress (v : Config n → ℝ) :
    flux (n+3) *ᵥ dress v = dress (current v) := by
  funext w
  by_cases h : negative w
  · have hn : (gauge w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr fun he => by
      simpa [he] using gauge_sq w
    apply mul_left_cancel₀ hn
    exact (flux_row v ⟨w,h⟩).trans (dress_sign _ ⟨w,h⟩).symm
  rw [flux,sum_mulVec,Finset.sum_apply,show dress (current v) w = 0 by simp [dress,h]]
  apply Finset.sum_eq_zero
  intro i _
  have he : ¬ negative (flip (i+1) (flip i w)) := by
    simpa only [negative,parity_flip,neg_neg] using h
  rw [← mulVec_mulVec,b_action,b_action]
  simp [dress,he]

end
end Theory.KitaevPauli.Ring.Duo
