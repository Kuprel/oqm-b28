import ClosureBound

/-!
# Exact numerical comparisons for periodic rings and a test for positive density
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevBlock.Closure
open Surface KitaevPauli Set
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}


def ceiling (α : ℝ) := α*(3*α - Real.sqrt (α^2+(1-α)^2))/2

theorem tighter (ha : α ∈ Icc 0 (1/2:ℝ)) : ceiling α ≤ α^2 := by
  have h : α ≤ Real.sqrt (α^2+(1-α)^2) := Real.le_sqrt_of_sq_le (by nlinarith)
  unfold ceiling
  nlinarith [mul_le_mul_of_nonneg_left h ha.1]

theorem criterion (ha : α ∈ Icc 0 (1/2:ℝ)) :
    densityE α = 0 ↔ ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ E, ground N α E → E ≤ ceiling α := by
  refine ⟨fun hz _ _ hN _ hE => optimized ha hz hN hE,fun h => (periodic_iff ha).mpr ?_⟩
  exact fun N _ hn E he => (h N hn E he).trans (tighter ha)

theorem one_ring (ha : α ∈ Icc 0 (1/2:ℝ)) {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {E : ℝ} (hE : ground N α E) (h : ceiling α < E) : 0 < densityE α :=
  lt_of_le_of_ne (density_nonneg ha) (fun k => h.not_ge ((criterion ha).mp k.symm N hN E hE))

theorem rational (ha : α ∈ Icc 0 (1/2:ℝ)) (hz : densityE α = 0)
    {N : ℕ} [NeZero N] (hN : 3 ≤ N) {E : ℝ} (hE : ground N α E) :
    481*E ≤ α*(742*α - 180) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hN
  linarith [variational_aux ha hz hE (9/20)]

theorem total {x c : ℝ} (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0)
    (hx : α ≤ x) (hx' : 180 ≤ 742*x) (hc : x*(742*x - 180) < 481*c)
    {N : ℕ} [NeZero N] (hN : 3 ≤ N) {E : ℝ} (hE : ground N α E) :
    0 < E ∧ E ≤ ceiling α ∧ E < c := by
  have hh := Ioo_subset_Icc_self ha
  refine ⟨Ring.energy_pos (by omega) ha hE,optimized hh hz hN hE,?_⟩
  have a := mul_le_mul_of_nonneg_left (show 742*α-180 ≤ 742*x-180 by linarith) ha.1.le
  have b := mul_le_mul_of_nonneg_right hx (show 0 ≤ 742*x-180 by linarith)
  linarith [rational hh hz hN hE]

theorem sizes {x c d : ℝ} (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0)
    (hx : α ≤ x) (hx' : 180 ≤ 742*x) (hc : x*(742*x - 180) < 481*c) (hd : c ≤ 503*d)
    {N : ℕ} [NeZero N] (hN : 503 ≤ N) {E : ℝ} (hE : ground N α E) :
    0 < E ∧ E < c ∧ 0 < E / N ∧ E / N < d := by
  have h : (503:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hp,_,hu⟩ := total ha hz hx hx' hc (by omega : 3 ≤ N) hE
  have hn : (0:ℝ) < N := by linarith
  refine ⟨hp,hu,div_pos hp hn,(div_lt_iff₀ hn).mpr ?_⟩
  nlinarith [show 0 < d by linarith]

theorem near_047 (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0)
    (hx : α ≤ 50000/106383) {N : ℕ} [NeZero N] (hN : 503 ≤ N)
    {E : ℝ} (hE : ground N α E) :
    0 < E ∧ E < 0.16488098 ∧ 0 < E / N ∧ E / N < 0.00032779519 :=
  sizes ha hz hx (by norm_num) (by norm_num) (by norm_num) hN hE

theorem near_046961 (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0)
    (hx : α ≤ 100000/212943) {N : ℕ} [NeZero N] (hN : 503 ≤ N)
    {E : ℝ} (hE : ground N α E) :
    0 < E ∧ E < 0.164460919 ∧ 0 < E / N ∧ E / N < 0.00032696008 :=
  sizes ha hz hx (by norm_num) (by norm_num) (by norm_num) hN hE

end
end Theory.KitaevBlock.Closure
