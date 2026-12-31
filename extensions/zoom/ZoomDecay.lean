import ZoomFees

/-!
# The discarded weight vanishes relative to the leading growth rate
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Zoom
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Real

def GoodTilt (n : ℕ) (a h t s : ℝ) :=
  exp (-a*h) * (1+level n (t*exp h)) < 1+radius n t s

theorem norm_limit {x : Vec n} (ht : 0 < t) (hx : Good (D t n) x s) :
    Tendsto (fun k : ℕ => ((1+radius n t s)⁻¹ ^ (2*k))^2 * put t (straight n (2*k)))
      atTop (𝓝 (((x ⬝ᵥ free n) • x) ⬝ᵥ ((x ⬝ᵥ free n) • x))) := by
  have he := free_limit ht hx
  have hc : Continuous (fun u : Vec n => u ⬝ᵥ u) := continuous_id.dotProduct continuous_id
  have hg := (hc.tendsto _).comp he
  simpa only [Function.comp_def,put_straight,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,pow_two,mul_assoc] using hg

theorem scale_eq {x y : ℝ} (hy : 0 < y) (k : ℕ) (d : ℝ) :
    (x⁻¹^(2*k))^2 * (z^(2*(2*k)) * d) =
      (((z*y/x)^(2*k))^2) * ((y⁻¹^(2*k))^2 * d) := by
  rw [pow_mul' z 2 (2*k),← mul_assoc,← mul_assoc,← mul_pow,← mul_pow,
    ← mul_pow,← mul_pow]
  have h : x⁻¹ * z = z*y/x*y⁻¹ := by
    rw [div_eq_mul_inv]
    calc
      x⁻¹ * z = x⁻¹ * z * (y*y⁻¹) := by rw [mul_inv_cancel₀ hy.ne',mul_one]
      _ = _ := by ring
  rw [h]

theorem decay (ht : 0 < t) (hg : GoodTilt n a h t s) :
    Tendsto (fun k : ℕ => ((1+radius n t s)⁻¹ ^ (2*k))^2 * fee n (2*k) a h t)
      atTop (𝓝 0) := by
  have hp : 0 < t * exp h := by positivity
  have hw := site hp n
  obtain ⟨v,w,hv⟩ := exists_good hw.dsym hw.neg hw.conn
  let x := 1+radius n t s
  let y := 1+radius n (t*exp h) w
  let d := exp (-a*h)*y/x
  have hy : 0 < y := add_pos_of_pos_of_nonneg one_pos (radius_nonneg hp hv)
  have he : exp (-a*h)*y < x := by
    apply lt_of_le_of_lt _ hg
    exact mul_le_mul_of_nonneg_left (by unfold y radius;linarith [sq_nonneg w])
      (exp_pos _).le
  have hx : 0 < x := lt_trans (by positivity) he
  have hd : d < 1 := (div_lt_one hx).mpr he
  have hd₀ : 0 ≤ d := (div_pos (mul_pos (exp_pos _) hy) hx).le
  have hl : Tendsto (fun k : ℕ => d^(2*k)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hd₀ hd).comp
      (tendsto_atTop_mono (f:=fun k : ℕ => k) (g:=fun k => 2*k) (by intro k;omega) tendsto_id)
  have hc := (hl.pow 2).mul (norm_limit hp hv)
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at hc
  refine hc.congr' (Eventually.of_forall fun k => ?_)
  exact (scale_eq (x:=x) (z:=exp (-a*h)) hy k (put _ _)).symm

end
end Theory.KitaevCut.Zoom
