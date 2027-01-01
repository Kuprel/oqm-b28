import SaddleTaylor

/-!
# Centering the phase and matching the quadratic drift
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Saddle
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {L : ℕ → ℕ}

def argument (x a d : ℂ) (k : ℕ) := (a*x+d*(step k:ℂ))*(step k:ℂ)

def factor (x a d : ℂ) (k : ℕ) := Complex.exp (argument x a d k)

theorem argument_limit (hl : Tendsto L atTop atTop)
    {a : ℕ → ℂ} {b : ℂ} (ha : Tendsto a atTop (𝓝 b)) (x d : ℂ) :
    Tendsto (fun k => argument x (a k) d (L k)) atTop (𝓝 0) := by
  have hs := step_limit hl
  simpa [argument] using ((ha.mul_const x).add (hs.const_mul d)).mul hs

theorem jump_square (hl : Tendsto L atTop atTop) (x : ℂ) :
    Tendsto (fun k => (L k:ℂ)*(jump x (L k))^2) atTop (𝓝 (x^2)) := by
  have hs := step_limit hl
  have hx : Tendsto (fun k => x * (step (L k):ℂ)) atTop (𝓝 0) := by
    simpa using hs.const_mul x
  have hw : Tendsto (fun k => (x + x^2*(step (L k):ℂ) * rest (x*(step (L k):ℂ)))^2)
      atTop (𝓝 (x^2)) := by
    simpa using ((((hs.const_mul (x^2)).mul (rest_limit hx)).const_add x).pow 2)
  refine hw.congr' ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with k hk
  rw [jump_eq]
  conv_lhs => rw [← one_mul (_^2),← scaled_sq hk]
  ring

def drift (x a b : ℂ) := (a/2+b-a^2/2)*x^2

theorem residual_eq (hk : 0 < k) (x a b d : ℂ) :
    (k:ℂ) * (1+a*jump x k+b*(jump x k)^2 - factor x a d k) =
      a*x^2 * rest (x*(step k:ℂ)) + b*((k:ℂ)*(jump x k)^2) - d -
        (a*x+d*(step k:ℂ))^2 * rest (argument x a d k) := by
  have he := rest_eq (argument x a d k)
  have hf : factor x a d k = 1 + argument x a d k +
      (argument x a d k)^2 * rest (argument x a d k) := by
    unfold factor
    linear_combination he
  rw [hf]
  have h := jump_eq x k
  calc
    _ = (k:ℂ)*(step k:ℂ)^2 * (a*x^2*rest (x*(step k:ℂ)) - d -
          (a*x+d*(step k:ℂ))^2 * rest (argument x a d k)) + b*((k:ℂ)*(jump x k)^2) := by
          unfold argument
          rw [h]
          ring
    _ = _ := by rw [scaled_sq hk];ring

theorem residual (hl : Tendsto L atTop atTop) {a b : ℕ → ℂ} {p q : ℂ}
    (ha : Tendsto a atTop (𝓝 p)) (hb : Tendsto b atTop (𝓝 q)) (x : ℂ) :
    Tendsto (fun k => (L k:ℂ)*(1+a k*jump x (L k)+b k*(jump x (L k))^2 -
      factor x (a k) (drift x p q) (L k))) atTop (𝓝 0) := by
  let d := drift x p q
  have hs := step_limit hl
  have hx : Tendsto (fun k => x * (step (L k):ℂ)) atTop (𝓝 0) := by
    simpa using hs.const_mul x
  have ht : Tendsto (fun k => a k*x+d*(step (L k):ℂ)) atTop (𝓝 (p*x)) := by
    simpa using (ha.mul_const x).add (hs.const_mul d)
  have he := ((((ha.mul_const (x^2)).mul (rest_limit hx)).add
    (hb.mul (jump_square hl x))).sub_const d).sub ((ht.pow 2).mul
      (rest_limit (argument_limit hl ha x d)))
  rw [show p*x^2*(1/2)+q*x^2-d-(p*x)^2*(1/2) = 0 by unfold d drift;ring] at he
  refine he.congr' ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with k hk
  exact (residual_eq hk x (a k) (b k) d).symm

end
end Theory.KitaevCut.Saddle
