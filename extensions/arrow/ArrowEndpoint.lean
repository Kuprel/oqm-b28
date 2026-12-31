import ArrowCompare
import ShadeSearch

/-!
# An exact comparison for insertion next to the counted endpoints
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Arrow
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Shade

theorem forward_top (x : Vec (n+1)) :
    kept (forward (n+1) *ᵥ x) = kept x + forward n *ᵥ kept x := by
  rw [forward_succ]
  have e := (block_pair (1+forward n) 0 (T n) (forward n) x).1
  exact e.trans (by rw [zero_mulVec,add_zero,add_mulVec,one_mulVec])

theorem forward_bottom (x : Vec (n+1)) :
    added (forward (n+1) *ᵥ x) = T n *ᵥ kept x + forward n *ᵥ added x := by
  rw [forward_succ]
  exact (block_pair (1+forward n) 0 (T n) (forward n) x).2

theorem forward_vac (x : Vec n) :
    (forward n *ᵥ x) (vac n) = (n:ℝ) * x (vac n) := by
  induction n with
  | zero => simp [forward_zero]
  | succ n ih =>
    change kept (forward (n+1) *ᵥ x) (vac n) = _ * kept x (vac n)
    rw [forward_top,Pi.add_apply,ih,Nat.cast_succ]
    ring

theorem sum_singles (x y : Vec n) : singleSum (x+y) = singleSum x + singleSum y := by
  induction n with
  | zero => change (0:ℝ) = 0+0;ring
  | succ n ih =>
    rw [single_step,sum_kept,sum_added,ih,Pi.add_apply,single_step x,single_step y]
    ring

theorem forward_singles (x : Vec n) :
    singleSum (forward n *ᵥ x) = (n:ℝ)*singleSum x + x (vac n) - (T n *ᵥ x) (vac n) := by
  induction n with
  | zero =>
    change (0:ℝ) = (↑(0:ℕ):ℝ) * 0 + _ - _
    rw [T,one_mulVec]
    simp
  | succ n ih =>
    rw [single_step,forward_top,forward_bottom,sum_singles,Pi.add_apply,forward_vac,ih,
      Nat.cast_succ,single_step]
    change _ = _ + kept x (vac n) - kept (T (n+1) *ᵥ x) (vac n)
    rw [(halves_T _).1]
    ring

theorem gain_formula (x : Vec n) :
    gain x (forward n *ᵥ x) = (x (vac n) - (T n *ᵥ x) (vac n)) * x (vac n) := by
  rw [gain,forward_vac,forward_singles]
  ring

theorem at_vac {x : Vec n} (hx : Fourier x) : 0 ≤ x (vac n) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact ih hx.top

theorem at_endpoint {x : Vec n} (hx : Fourier x) :
    0 ≤ gain x (forward n *ᵥ x) := by
  rw [gain_formula]
  exact mul_nonneg (at_vac hx.single.2) (at_vac hx)

theorem Fourier_walk {x : Vec n} (hx : Fourier x) (ht : 0 ≤ t) :
    Fourier (walk n t *ᵥ x) := by
  rw [walk,layer,← add_assoc,← real_natural,add_mulVec,smul_mulVec]
  exact hx.stay.add (hx.mark.scale ht)

theorem Fourier_vector (ht : 0 ≤ t) (n m : ℕ) : Fourier (vector t n m) := by
  induction m with
  | zero => rw [vector,pow_zero,one_mulVec];exact Shade.all n
  | succ m ih =>
    rw [vector,pow_succ',← mulVec_mulVec]
    exact Fourier_walk ih ht

theorem first_pass (ht : 0 ≤ t) (n m : ℕ) : Pass n 0 m t := by
  rw [Pass,changeAt,pow_zero,one_mulVec,one_mulVec]
  exact at_endpoint (Fourier_vector ht n m)

end
end Theory.KitaevCut.Arrow
