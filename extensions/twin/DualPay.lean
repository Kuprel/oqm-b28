import DualReward

/-! The fixed two-site operator and its exact integral three-site reward. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Window.Dual
open Finset

def val : ℕ → ℕ → ℤ
  | 0, 0 | 1, 1 => -273
  | 0, 3 | 2, 1 => -4210
  | 3, 0 | 1, 2 => -10
  | 3, 3 | 2, 2 => -1823
  | _, _ => 0

noncomputable def fixed : Mat := fun x y => (val x y : ℝ) / 4096

theorem fixed_twist : Twist fixed := by
  have h : ∀ i < 2^2, ∀ j < 2^2, val (i ^^^ 1) (j ^^^ 1) = val j i := by decide
  intro i hi j hj
  rw [fixed, fixed, h i hi j hj]

def si (x i : ℕ) : ℤ := if x.testBit i then -1 else 1
def side (x y : ℕ) : ℤ := if x%2 = y%2 then val (x/2) (y/2) else 0

def integral (D u x y : ℕ) : ℤ :=
  let g := (D:ℤ) + u
  (if x = y then 2*g*(2-si x 1-si x 2)*2^24 else 0)
    + ((D:ℤ)*si x 0-g) * side x y * 4096 + ((D:ℤ)*si y 0-g) * side y x * 4096
    - (if y = x ^^^ (3 <<< 1) then 2*(g-(D:ℤ)*si x 0)*2^24 else 0)
    - (D:ℤ) * ∑ z ∈ range (2^3), side z x * side z y

theorem si_cast (x i : ℕ) : (si x i : ℝ) = sgnb x i := by
  simp [si, sgnb]

theorem side_cast (x y : ℕ) : (side x y : ℝ) = 4096 * lft fixed x y := by
  rw [side, lft, fixed]
  split <;> push_cast <;> ring

theorem integral_cast {D : ℕ} (hd : 0 < (D:ℝ)) (u x y : ℕ) :
    (integral D u x y : ℝ) = 2^24 * (D:ℝ) * reward (u / (D:ℝ)) fixed x y := by
  have sq : (∑ z ∈ range (2^3), (side z x : ℝ) * (side z y : ℝ)) = 2^24 * sqL fixed x y := by
    rw [sqL, mul_sum]
    exact sum_congr rfl fun _ _ => by rw [side_cast, side_cast]; ring
  dsimp only [integral, reward]
  push_cast
  rw [show (2:ℕ)^3 = 8 by decide] at sq
  rw [sq, side_cast, side_cast, si_cast, si_cast, si_cast, si_cast]
  split_ifs <;> field_simp <;> ring

end Theory.KitaevCut.Window.Dual
