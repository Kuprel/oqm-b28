import CoverCosts

/-!
# Reading every singleton by a bit flip
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cover
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Odds
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

def flipAt : ∀ n, ℕ → Mat n
  | 0, _ => 1
  | n+1, 0 => T (n+1)
  | n+1, j+1 => twin (flipAt n j)

theorem flip_pos (n j : ℕ) : Positive (flipAt n j) := by
  induction n generalizing j with
  | zero => exact (allowed_one 0).pos
  | succ n ih =>
    cases j with
    | zero => exact (site (by norm_num : (0:ℝ)<1) (n+1)).tpos
    | succ j => exact (ih j).up

theorem flip_free (n j : ℕ) : flipAt n j *ᵥ free n = free n := by
  induction n generalizing j with
  | zero => rw [flipAt,one_mulVec]
  | succ n ih =>
    cases j with
    | zero =>
      rw [flipAt]
      funext i
      cases i with
      | inl p => exact congrFun (halves_T (free (n+1))).1 p
      | inr p => exact congrFun (halves_T (free (n+1))).2 p
    | succ j =>
      rw [flipAt]
      have h := twin_act (flipAt n j) (free (n+1))
      change kept _ = flipAt n j *ᵥ free n ∧ added _ = flipAt n j *ᵥ free n at h
      rw [ih] at h
      funext i
      cases i with
      | inl p => exact congrFun h.1 p
      | inr p => exact congrFun h.2 p

theorem flip_ends (n : ℕ) (v : Vec (n+1)) :
    (flipAt (n+1) 0 *ᵥ v) (vac (n+1)) = added v (vac n) := by
  rw [flipAt]
  exact congrFun (halves_T v).1 (vac n)

theorem flip_skip (n j : ℕ) (v : Vec (n+1)) :
    (flipAt (n+1) (j+1) *ᵥ v) (vac (n+1)) =
      (flipAt n j *ᵥ kept v) (vac n) := by
  rw [flipAt]
  exact congrFun (twin_act _ v).1 (vac n)

end
end Theory.KitaevCut.Cover
