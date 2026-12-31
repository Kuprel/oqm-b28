import CascadeSum

/-!
# The logarithmic fall between positive and zero density
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cascade
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {u v : Vec n} {x y w d g M : ℝ}

theorem positive_cost (hx : 0 < x) (hf : 0 < Descent.limit x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * ((n:ℝ)+1) ≤ (signed n x)^2 := by
  refine ⟨Descent.limit x / 8,by positivity,?_⟩
  filter_upwards [(Descent.level_limit hx).eventually
    (Ioi_mem_nhds (show Descent.limit x / 2 < Descent.limit x by linarith)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8 / Descent.limit x))] with n hn hN
  obtain ⟨u,hu⟩ := witness n hx
  have he : Descent.limit x / 2 ≤ Descent.cost x u :=
    le_trans (le_of_lt hn) (Descent.level_le hx hu.unit)
  rw [Descent.cost,le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)] at he
  have h8 := (div_le_iff₀ hf).mp hN
  linarith only [he.trans (upper_square hu),sq_nonneg (|signed n x|-1),
    sq_abs (signed n x),h8,hf]

def floorCost (n : ℕ) (g : ℝ) := ((n:ℝ)+1)/(Real.exp g)^2

theorem floor_spec (n : ℕ) (g : ℝ) : (n:ℝ)+1 = floorCost n g * Real.exp g ^ 2 :=
  (div_mul_cancel₀ _ (by positivity : Real.exp g ^ 2 ≠ 0)).symm

theorem floor_large (h : 9 * Real.exp g ^ 2 ≤ (n:ℝ)+1) : 9 ≤ floorCost n g :=
  (le_div_iff₀ (by positivity)).mpr h

theorem height_gap (hr : 0 < r) (hb : bulk r = 0) (hc : 0 < c)
    (hm : c*((n:ℝ)+1) ≤ (signed n x)^2)
    (hg : -Real.log c ≤ g) (hn : 9 * Real.exp g ^ 2 ≤ (n:ℝ)+1) :
    g ≤ height n (floorCost n g) x - height n (floorCost n g) r := by
  have hz := floor_large hn
  have hs : (signed n r)^2 ≤ floorCost n g := by
    have h := (sq_le_sq₀ (abs_nonneg _) (show (0:ℝ) ≤ 2 by norm_num)).mpr (endpoint hr hb n)
    linarith only [hz,h,sq_abs (signed n r)]
  rw [height,height,max_eq_left hs]
  have h1 := Real.log_le_log (by positivity) (hm.trans
    (le_max_right (floorCost n g) ((signed n x)^2)))
  rw [Real.log_mul hc.ne' (by positivity), floorCost] at h1
  rw [floorCost,Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_exp]
  push_cast
  linarith only [h1,hg]

end
end Theory.KitaevCut.Cascade
