import Kitaev.Cut.Ramp0
import Kitaev.Cut.Layout

/-! An envelope specified at the attainable contents of a block.
The bounds at consecutive counts give a global Lipschitz extension. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count
open Finset Window
noncomputable section

theorem count_exists {s B b : ℕ} (hb : b < B) (x : ℕ) :
    ∃ k : ℕ, k < 801 ∧ blk s B (b:ℤ) x = (k:ℝ)/800 := by
  let hits := (range 800).filter fun j => emp (s+847*b+j) 12 x = 1
  have le : hits.card ≤ 800 := (card_filter_le ..).trans (by simp)
  refine ⟨hits.card, Nat.lt_succ_of_le le, ?_⟩
  rw [blk_nat hb]
  have sum : (∑ j ∈ range 800, emp (s+847*b+j) 12 x) = ∑ _j ∈ hits, (1:ℝ) := by
    unfold hits
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rcases emp01 (s+847*b+i) 12 x with h|h <;> simp [h]
  rw [sum, sum_const, nsmul_eq_mul, mul_one]

theorem cell_count (k : ℕ) : cell 200 ((k:ℝ)/800) = min (k/4) 199 := by
  rw [cell, show (↑(200:ℕ) : ℝ) * (k/800) = k/4 by push_cast; ring]
  rw [show ⌊(k:ℝ)/4⌋₊ = k/4 by
    apply (Nat.floor_eq_iff (by positivity)).mpr
    have a : ((k/4 : ℕ):ℝ)*4 ≤ k := by exact_mod_cast (by omega : k/4*4 ≤ k)
    have b : (k:ℝ) < ((k/4 : ℕ)+1:ℝ)*4 := by exact_mod_cast (by omega : k < (k/4+1)*4)
    constructor <;> linarith]

structure Profile (u : ℕ → ℝ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  bounds : ∀ k < 801, 0 ≤ u k ∧ u k ≤ 1
  step : ∀ k < 800, |u (k+1) - u k| ≤ L / 800

namespace Profile
variable {u : ℕ → ℝ} {L : ℝ} (h : Profile u L)
include h

theorem across {i j : ℕ} (le : i ≤ j) (hi : j < 801) :
    |u j - u i| ≤ L * ((j:ℝ)/800 - (i:ℝ)/800) := by
  induction j, le using Nat.le_induction with
  | base => simp
  | succ j lo ih =>
    have a := abs_sub_le (u (j+1)) (u j) (u i)
    have b := h.step j (by omega)
    rw [Nat.cast_succ]
    linarith only [a,b,ih (by omega)]

theorem all {i j : ℕ} (hi : i < 801) (hj : j < 801) :
    u j - u i ≤ L * |(j:ℝ)/800 - (i:ℝ)/800| := by
  rcases le_total i j with le|le
  · exact (le_abs_self _).trans ((h.across le hj).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) h.nonneg))
  rw [abs_sub_comm]
  have a := (abs_le.mp (h.across le hi)).1
  have b := mul_le_mul_of_nonneg_left (le_abs_self ((i:ℝ)/800 - (j:ℝ)/800)) h.nonneg
  linarith

omit h in
private theorem inhabited : (range 801).Nonempty := ⟨0,by simp⟩

def cone (u : ℕ → ℝ) (L y : ℝ) : ℝ :=
  (range 801).sup' inhabited (fun j => u j - L * |(j:ℝ)/800 - y|)

theorem cone_at {i : ℕ} (hi : i < 801) : cone u L (i/800) = u i := by
  apply le_antisymm
  · unfold cone; apply Finset.sup'_le
    intro j hj
    linarith only [h.all hi (mem_range.mp hj)]
  · have le := Finset.le_sup' (f := fun j : ℕ => u j - L * |(j:ℝ)/800 - i/800|)
      (mem_range.mpr hi)
    simpa only [cone, sub_self, abs_zero, mul_zero, sub_zero] using le

theorem cone_bound (y z : ℝ) : cone u L y ≤ cone u L z + L*|y-z| := by
  unfold cone; apply Finset.sup'_le
  intro i hi
  have lo : u i - L * |(i:ℝ)/800 - z| ≤ cone u L z :=
    Finset.le_sup' (f := fun j : ℕ => u j - L * |(j:ℝ)/800 - z|) hi
  unfold cone at lo
  have t := mul_le_mul_of_nonneg_left (abs_sub_le ((i:ℝ)/800) y z) h.nonneg
  linarith

def z (u : ℕ → ℝ) (L y : ℝ) := max 0 (min 1 (cone u L y))

theorem z_at {i : ℕ} (hi : i < 801) : z u L (i/800) = u i := by
  rw [z, h.cone_at hi, min_eq_right (h.bounds i hi).2, max_eq_right (h.bounds i hi).1]

theorem lip (a b : ℝ) : |z u L a - z u L b| ≤ L*|a-b| := by
  unfold z
  rw [max_comm (0:ℝ), max_comm (0:ℝ) (min 1 (cone u L b))]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  have x := h.cone_bound a b
  have y := h.cone_bound b a
  rw [abs_sub_comm b a] at y
  refine max_le (by rw [sub_self, abs_zero]; exact mul_nonneg h.nonneg (abs_nonneg _)) ?_
  rw [abs_le]
  constructor <;> linarith

def g (u : ℕ → ℝ) (L : ℝ) (i : Fin 2) (y : ℝ) : ℝ :=
  ![Ramp0.cs 0 (z u L y), Ramp0.sn 0 (z u L y)] i

omit h in
theorem g0 (u : ℕ → ℝ) (L y : ℝ) : 0 ≤ g u L 0 y := by
  have a : 0 ≤ z u L y := le_max_left _ _
  have b : z u L y ≤ 1 := max_le zero_le_one (min_le_left _ _)
  change 0 ≤ Ramp0.cs 0 _
  simp only [Ramp0.cs, mul_zero, add_zero, one_pow, sub_zero]
  exact div_nonneg (by nlinarith) (by positivity)

omit h in
theorem g1 (u : ℕ → ℝ) (L y : ℝ) : ∑ i, g u L i y ^ 2 = 1 := by
  rw [Fin.sum_univ_two, add_comm]
  exact Ramp0.circ _ _

theorem g2 (a b : ℝ) : ∑ i, (g u L i a - g u L i b)^2 ≤ 4*L^2*(a-b)^2 := by
  rw [Fin.sum_univ_two, add_comm]
  refine (Ramp0.chord 0 (z u L a) (z u L b)).le.trans ?_
  have s := pow_le_pow_left₀ (abs_nonneg _) (h.lip a b) 2
  rw [sq_abs, mul_pow, sq_abs] at s
  have d : 1 ≤ (1+z u L a^2)*(1+z u L b^2) := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _))
  exact (div_le_self (by positivity) d).trans (by linarith only [s])

theorem g_at {i : ℕ} (hi : i < 801) :
    g u L 0 (i/800) = (1-u i^2)/(1+u i^2) := by
  change Ramp0.cs 0 _ = _
  rw [h.z_at hi]
  simp [Ramp0.cs]

end Profile
end
end Theory.KitaevCut.Count
