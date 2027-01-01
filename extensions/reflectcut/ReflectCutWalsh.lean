import ReflectCutInsert

/-!
# An explicit orthogonal reflection on cut vectors
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.ReflectCut
open Kink Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

theorem alt_orth (x y : V n) : dup n x ⬝ᵥ alt y = 0 := by
  induction n with
  | zero =>
    rw [byFirst]
    change lo (dup 0 x) ⬝ᵥ lo (alt y) + hi (dup 0 x) ⬝ᵥ hi (alt y) = 0
    rw [dlo0,dhi0,alo0,ahi0,dotProduct_neg,add_neg_cancel]
  | succ n ih =>
    rw [byFirst]
    change lo (dup (n+1) x) ⬝ᵥ lo (alt y) + hi (dup (n+1) x) ⬝ᵥ hi (alt y) = 0
    rw [dlo,dhi,alo,ahi,dotProduct_neg,ih,ih,neg_zero,add_zero]

theorem alt_norm (x y : V n) : alt x ⬝ᵥ alt y = 2 * (x ⬝ᵥ y) := by
  rw [alt,alt,Ldot,Kink.norm]

def f : ℝ := Real.sqrt 2 / 2

theorem f_pos : 0 < f := by unfold f; positivity

theorem f_sq : f * f = 1/2 := by
  unfold f
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

noncomputable def walsh : ∀ n, V n → V n
  | 0, x => x
  | n+1, x => f • (dup n (walsh n (lo x)) + alt (walsh n (hi x)))

theorem iso (x y : V n) : walsh n x ⬝ᵥ walsh n y = x ⬝ᵥ y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walsh,walsh,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,f_sq,add_dotProduct,dotProduct_add,dotProduct_add,Kink.norm,alt_norm,
      alt_orth,dotProduct_comm (alt _),alt_orth,ih,ih]
    change 1 / 2 * (2 * (lo x ⬝ᵥ lo y) + 0 + (0 + 2 * (hi x ⬝ᵥ hi y))) = x ⬝ᵥ y
    rw [byFirst x y]
    unfold lo hi
    ring

theorem wadd (x y : V n) : walsh n (x+y) = walsh n x + walsh n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walsh,walsh,walsh,lo_add,hi_add,ih,ih,dadd,aadd]
    module

theorem wscale (r : ℝ) (x : V n) : walsh n (r • x) = r • walsh n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walsh,walsh,lo_scale,hi_scale,ih,ih,dscale,ascale]
    module

theorem wneg (x : V n) : walsh n (-x) = -walsh n x := by
  simpa only [neg_one_smul] using wscale (-1) x

theorem wsub (x y : V n) : walsh n (x-y) = walsh n x - walsh n y := by
  rw [sub_eq_add_neg,wadd,wneg,sub_eq_add_neg]

end
end Theory.KitaevCut.ReflectCut
