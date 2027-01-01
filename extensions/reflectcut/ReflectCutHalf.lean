import ReflectCutGround

/-!
# Recovering the two branches from last-bit averages
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.ReflectCut
open Kink Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

theorem avg_add (x y : V (n+1)) :
    avg n (x+y) = avg n x + avg n y := by
  induction n with
  | zero =>
    funext i
    change (lo x () + lo y () + (hi x () + hi y ())) / 2 =
      (lo x () + hi x ()) / 2 + (lo y () + hi y ()) / 2
    ring
  | succ n ih => exact by_parts (ih (lo x) (lo y)) (ih (hi x) (hi y))

theorem avg_scale (r : ℝ) (x : V (n+1)) :
    avg n (r • x) = r • avg n x := by
  induction n with
  | zero =>
    funext i
    change (r * lo x () + r * hi x ()) / 2 = r * ((lo x () + hi x ()) / 2)
    ring
  | succ n ih => exact by_parts (ih (lo x)) (ih (hi x))

theorem avg_neg (x : V (n+1)) : avg n (-x) = -(avg n x) := by
  simpa only [neg_one_smul] using avg_scale (-1) x

theorem avg_alt (x : V n) : avg n (alt x) = 0 := by
  induction n with
  | zero =>
    funext i
    change (lo (alt x) () + hi (alt x) ()) / 2 = 0
    rw [alo0,ahi0,show (-x) () = -(x ()) from rfl,add_neg_cancel,zero_div]
  | succ n ih =>
    apply by_parts
    · change avg n (lo (alt x)) = 0
      rw [alo,ih]
    · change avg n (hi (alt x)) = 0
      rw [ahi,avg_neg,ih,neg_zero]

theorem first (x : V (n+1)) :
    avg n (walsh (n+1) x) = f • walsh n (lo x) := by
  rw [walsh,avg_scale,avg_add,Kink.left,avg_alt,add_zero]

theorem second (x : V (n+1)) :
    avg n (L (n+1) *ᵥ walsh (n+1) x) = f • walsh n (hi x) := by
  rw [← wT,first,Tlo]

theorem avg_bound {x : V (n+1)} (h : ∀ i, 0 < x i) (i : Cube n) :
    |avg n (L (n+1) *ᵥ x) i| < avg n x i := by
  induction n with
  | zero =>
    change |(lo (L 1 *ᵥ x) () + hi (L 1 *ᵥ x) ()) / 2| <
      (lo x () + hi x ()) / 2
    rw [Llo,Lhi,L,one_mulVec,one_mulVec,show (-hi x) () = -(hi x ()) from rfl,abs_lt]
    have a : 0 < lo x () := h _
    have b : 0 < hi x () := h _
    constructor <;> linarith
  | succ n ih =>
    cases i with
    | inl i =>
      change |avg n (lo (L (n+1+1) *ᵥ x)) i| < avg n (lo x) i
      rw [Llo]
      exact ih (x := lo x) (fun j => h _) i
    | inr i =>
      change |avg n (hi (L (n+1+1) *ᵥ x)) i| < avg n (hi x) i
      rw [Lhi,avg_neg,Pi.neg_apply,abs_neg]
      exact ih (x := hi x) (fun j => h _) i

theorem strict {x : V (n+1)} (h : ∀ i, 0 < walsh (n+1) x i) (i : Cube n) :
    |walsh n (hi x) i| < walsh n (lo x) i := by
  have b := avg_bound h i
  rw [second,first,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    abs_mul,abs_of_pos f_pos] at b
  exact (mul_lt_mul_iff_right₀ f_pos).mp b

end
end Theory.KitaevCut.ReflectCut
