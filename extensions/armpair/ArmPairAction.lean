import ArmPairSlice

/-! The two parity rows of the one-pin charge. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmPair
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

theorem part_first (i : Bool) (w : V (n+2)) :
    first (part i w) = part i (first w) := rfl

theorem part_second (i : Bool) (w : V (n+2)) :
    second (part i w) = part (!i) (second w) := rfl

theorem part_sub (i : Bool) (w z : V (n+1)) :
    part i (w-z) = part i w - part i z := rfl

theorem part_add (i : Bool) (w z : V (n+1)) :
    part i (w+z) = part i w + part i z := rfl

theorem part_smul (i : Bool) (t : ℝ) (w : V (n+1)) :
    part i (t • w) = t • part i w := rfl

theorem part_arm (t : ℝ) (w : V (n+1)) (i : Bool) (z : Cube n) :
    part i (arm t (n+1) *ᵥ w) z =
      (sign i * (1+t) - parity n z) * part i w z + (arm t n *ᵥ part (!i) w) z := by
  induction n generalizing i with
  | zero =>
    cases z
    cases i
    · change first (arm t 1 *ᵥ w) () = (1*(1+t)-1)*first w () +
        (arm t 0 *ᵥ second w) ()
      rw [arm_left,arm_zero]
      simp only [smul_mulVec,one_mulVec]
      change t*first w () + t*second w () = (1*(1+t)-1)*first w () + t*second w ()
      ring
    · change second (arm t 1 *ᵥ w) () = (-1*(1+t)-1)*second w () +
        (arm t 0 *ᵥ first w) ()
      rw [arm_right,arm_zero,show T 0 = 1 from rfl]
      simp only [smul_mulVec,one_mulVec]
      change t*first w () - t*second w () - 2*second w () =
        (-1*(1+t)-1)*second w () + t*first w ()
      ring
  | succ n ih =>
    cases z with
    | inl z =>
      change first (part i (arm t (n+2) *ᵥ w)) z =
        (sign i * (1+t) - parity n z) * first (part i w) z +
        first (arm t (n+1) *ᵥ part (!i) w) z
      rw [part_first,arm_left,part_add,part_smul,Pi.add_apply,ih,arm_left,
        part_first,part_first,part_second]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Bool.not_not]
      ring
    | inr z =>
      change second (part i (arm t (n+2) *ᵥ w)) z =
        (sign i * (1+t) - -parity n z) * second (part i w) z +
        second (arm t (n+1) *ᵥ part (!i) w) z
      rw [part_second,arm_right,part_sub,part_sub,part_smul,part_smul,part_flip,
        Pi.sub_apply,Pi.sub_apply,ih,arm_right,part_second,part_first,part_second]
      have hs : sign (!i) = -sign i := by cases i <;> simp [sign]
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Bool.not_not,hs]
      ring

theorem part_dir (w : V (n+1)) (i : Bool) (z : Cube n) :
    part i (direction (n+1) *ᵥ w) z =
      sign i * part i w z + (direction n *ᵥ part (!i) w) z := by
  have h (m : ℕ) : arm 1 m = arm 0 m + direction m := by
    rw [arm,arm,affine 1 0,sub_zero,one_smul]
    abel
  have h1 := part_arm 1 w i z
  rw [h,h,add_mulVec,part_add,Pi.add_apply,part_arm,add_mulVec,Pi.add_apply] at h1
  linarith only [h1]

theorem slope_pair (w : V (n+1)) :
    slope w = part false w ⬝ᵥ part false w - part true w ⬝ᵥ part true w +
      2 * (part false w ⬝ᵥ (direction n *ᵥ part true w)) := by
  have h (i : Bool) : part i (direction (n+1) *ᵥ w) =
      sign i • part i w + direction n *ᵥ part (!i) w := funext (part_dir w i)
  unfold ArmDrop.slope
  rw [dot,h,h]
  simp only [sign,Bool.not_true,Bool.not_false,dotProduct_add,dotProduct_smul,smul_eq_mul]
  rw [symm_dot (direction_symm n) (part true w) (part false w),
    dotProduct_comm (direction n *ᵥ part true w)]
  ring

end
end Theory.KitaevCut.ArmPair
