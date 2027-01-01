import ReflectCutBlock

/-!
# Constant and signed extensions by one last bit
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.ReflectCut
open Kink Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

theorem dadd (x y : V n) : dup n (x + y) = dup n x + dup n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact by_parts (ih (lo x) (lo y)) (ih (hi x) (hi y))

theorem dscale (r : ℝ) (x : V n) : dup n (r • x) = r • dup n x := by
  induction n with
  | zero => rfl
  | succ n ih => exact by_parts (ih (lo x)) (ih (hi x))

theorem dneg (x : V n) : dup n (-x) = -dup n x := by
  simpa only [neg_one_smul] using dscale (-1) x

theorem dsub (x y : V n) : dup n (x - y) = dup n x - dup n y := by
  rw [sub_eq_add_neg,dadd,dneg,sub_eq_add_neg]

theorem dlo (x : V (n+1)) : lo (dup (n+1) x) = dup n (lo x) := rfl
theorem dhi (x : V (n+1)) : hi (dup (n+1) x) = dup n (hi x) := rfl

theorem Tdup (x : V n) : T (n+1) *ᵥ dup n x = dup n (T n *ᵥ x) := by
  cases n with
  | zero =>
    rw [show T 0 = 1 by rw [T],one_mulVec]
    apply by_parts
    · rw [Tlo]; rfl
    · rw [Thi]; rfl
  | succ n =>
    apply by_parts
    · rw [Tlo,dlo,dhi,Tlo]
    · rw [Thi,dhi,dlo,Thi]

theorem Ldot (x y : V n) : (L n *ᵥ x) ⬝ᵥ (L n *ᵥ y) = x ⬝ᵥ y := by
  rw [← OneField.tail,← symm_dot (OneField.symm n n),mulVec_mulVec,OneField.square,one_mulVec]

def alt (x : V n) := L (n+1) *ᵥ dup n x

theorem Lalt (x : V n) : L (n+1) *ᵥ alt x = dup n x := by
  rw [alt,mulVec_mulVec,L_sq,one_mulVec]

theorem alo (x : V (n+1)) : lo (alt x) = alt (lo x) := by rw [alt,Llo,dlo]; rfl
theorem ahi (x : V (n+1)) : hi (alt x) = -alt (hi x) := by rw [alt,Lhi,dhi]; rfl

theorem aadd (x y : V n) : alt (x+y) = alt x + alt y := by
  rw [alt,dadd,mulVec_add]; rfl

theorem ascale (r : ℝ) (x : V n) : alt (r • x) = r • alt x := by
  rw [alt,dscale,mulVec_smul]; rfl

theorem aneg (x : V n) : alt (-x) = -alt x := by
  simpa only [neg_one_smul] using ascale (-1) x

theorem asub (x y : V n) : alt (x-y) = alt x - alt y := by
  rw [sub_eq_add_neg,aadd,aneg,sub_eq_add_neg]

theorem Talt (x : V n) : T (n+1) *ᵥ alt x = -alt (T n *ᵥ x) := by
  cases n with
  | zero =>
    rw [show T 0 = 1 by rw [T],one_mulVec]
    apply by_parts
    · rw [Tlo]
      change hi (L 1 *ᵥ dup 0 x) = -lo (L 1 *ᵥ dup 0 x)
      rw [Lhi,Llo]
      rfl
    · rw [Thi]
      change lo (L 1 *ᵥ dup 0 x) = -hi (L 1 *ᵥ dup 0 x)
      rw [Llo,Lhi,neg_neg]
      rfl
  | succ n =>
    apply by_parts
    · rw [Tlo,ahi]
      change -alt (hi x) = -lo (alt (T (n+1) *ᵥ x))
      rw [alo,Tlo]
    · rw [Thi,alo]
      change alt (lo x) = -hi (alt (T (n+1) *ᵥ x))
      rw [ahi,Thi,neg_neg]

end
end Theory.KitaevCut.ReflectCut
