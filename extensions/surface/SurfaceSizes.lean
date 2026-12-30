import SurfaceRing

/-! # Numerical consequences for every periodic ring with at least 503 sites -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Theory.KitaevBlock.Surface
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}

open Set

theorem sizes {x c d : ℝ} (ha : α ∈ Ioo (0:ℝ) (1/2))
    (hz : densityE α = 0) (hx : α ≤ x) (hc : x^2 < c) (hd : c ≤ 503*d)
    {N : ℕ} [NeZero N] (hN : 503 ≤ N) {E : ℝ} (hE : ground N α E) :
    0 < E ∧ E < c ∧ 0 < E / N ∧ E / N < d := by
  have h : (503:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hp,hb,_⟩ := restored_bound ha hz (by omega : 3 ≤ N) hE
  have hu : E < c := hb.trans_lt ((pow_le_pow_left₀ ha.1.le hx 2).trans_lt hc)
  have hn : (0:ℝ) < N := by linarith
  refine ⟨hp,hu,div_pos hp hn,(div_lt_iff₀ hn).mpr ?_⟩
  nlinarith [show 0 < d by linarith]

theorem near_047 (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0)
    (hx : α ≤ 50000/106383) {N : ℕ} [NeZero N] (hN : 503 ≤ N)
    {E : ℝ} (hE : ground N α E) :
    0 < E ∧ E < 0.220899912 ∧ 0 < E / N ∧ E / N < 0.000439165 :=
  sizes ha hz hx (by norm_num) (by norm_num) hN hE

theorem near_046961 (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0)
    (hx : α ≤ 100000/212943) {N : ℕ} [NeZero N] (hN : 503 ≤ N)
    {E : ℝ} (hE : ground N α E) :
    0 < E ∧ E < 0.220533 ∧ 0 < E / N ∧ E / N < 0.000438436 :=
  sizes ha hz hx (by norm_num) (by norm_num) hN hE

end
end Theory.KitaevBlock.Surface
