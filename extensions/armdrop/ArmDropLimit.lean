import ArmDropForce

/-! Scaling the tilted comparison by the site count. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmDrop
open Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}

def level (x : ℝ) := x * (√(2 * bulk x) / (x/(2+x)))

def scaled (K c x : ℝ) (n : ℕ) := cost K c x ((x * (signal x n / √(weight n)))^2)

theorem level_pos (ha : 0 < a) (hh : 0 < bulk a) : 0 < level a := by
  unfold level
  positivity

theorem level_zero (hh : bulk b = 0) : level b = 0 := by simp [level,hh]

theorem cost_limit (ha : 0 < a) (K c : ℝ) :
    Tendsto (scaled K c a) atTop (𝓝 (cost K c a ((level a)^2))) := by
  unfold scaled cost level weight
  exact ((((signal_limit ha).const_mul a).pow 2).add_const c).const_mul (Real.exp (2*K*a))

theorem cost_eq (ha : 0 < a) (hu : Good (arm a n) u s) (K c : ℝ) :
    scaled K c a n * weight n = cost K (c * weight n) a (s^2) := by
  unfold scaled cost
  have hn := weight_pos n
  rw [signed_signal ha hu,← mul_div_assoc,mul_assoc,add_mul,div_pow,
    Real.sq_sqrt hn.le,div_mul_cancel₀ _ hn.ne']

theorem choose_shift (ha : 0 < a) (hb : 0 < b) (hh : 0 < bulk a) (hz : bulk b = 0) (K : ℝ) :
    ∃ c > 0, ∀ᶠ n in atTop, scaled K c b n < scaled K c a n := by
  let c := Real.exp (2*K*a) * (level a)^2 / Real.exp (2*K*b)
  have hl := level_pos ha hh
  have hc : 0 < c := by unfold c; positivity
  have hd : cost K c b ((level b)^2) < cost K c a ((level a)^2) := by
    unfold cost
    rw [level_zero hz,zero_pow (by decide : 2 ≠ 0),zero_add,
      show Real.exp (2*K*b)*c = Real.exp (2*K*a)*(level a)^2 from
        mul_div_cancel₀ _ (Real.exp_pos _).ne']
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hc) (Real.exp_pos _)
  exact ⟨c,hc,(cost_limit hb _ _).eventually_lt (cost_limit ha _ _) hd⟩

end
end Theory.KitaevCut.ArmDrop
