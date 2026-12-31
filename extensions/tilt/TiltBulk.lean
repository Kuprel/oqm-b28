import TiltSum

/-!
# Summing a lower bound modulo translates gives a density bound
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevBlock.Tilt
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σz)
open Surface Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {m n d : ℕ} {a b l h c r s t u z α β : ℝ}

theorem demand (n d : ℕ) {B : Register (n+2)} (hB : Bᴴ = B)
    (hc : 0 ≤ c) (low : a • (1 : Register (n+3)) ≤
       c • band n α + (back B 1 - front 1 B)) :
    (((d+1 : ℕ) : ℝ) * a - ends B) • (1 : Register (n+2+d+1)) ≤
      c • lineSq (n+2+d) α := by
  have h (i : ℕ) : a • (1 : Register (n+2+d+1)) ≤
      c • move 1 (band n α) d i + (move 1 (back B 1) d i - move 1 (front 1 B) d i) := by
    simpa only [move_smul,move_one,move_add,move_sub] using move_mono low d i
  have he := Finset.sum_le_sum (s := Finset.range (d+1)) fun i _ => h i
  rw [Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    Finset.sum_add_distrib,← Finset.smul_sum,end_terms] at he
  rw [sub_smul, sub_le_iff_le_add]
  exact he.trans (add_le_add (smul_le_smul_of_nonneg_left (sum_band n d α) hc) (ends_upper hB d))

theorem transfer (n : ℕ) (hc : 0 < c)
    (h : a • (1 : Register (n+1)) ≤ c • lineSq n α) :
    a ≤ 2*c*cutE α (n+1) := by
  have hh := smul_le_smul_of_nonneg_left h (show 0 ≤ 1/(2*c) by positivity)
  rw [smul_smul,smul_smul,show 1/(2*c)*c = 1/2 by field_simp] at hh
  have he : energy (block n α) = (1/2 : ℝ) • lineSq n α := by
    rw [lineSq, energy, ← Complex.coe_smul (1/2 : ℝ), Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
  have hl : 1/(2*c)*a ≤ cutE α (n+1) := by
    obtain ⟨_, ψ, hv, heig⟩ := cut_bottom n α
    apply eigen_ge _ hv heig
    rw [Complex.coe_smul, ← nonneg_iff_posSemidef, sub_nonneg, he]
    exact hh
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity : 0 < 2*c)] at hl
  linarith only [hl]

theorem bulk (n : ℕ) {B : Register (n+2)} (hB : Bᴴ = B)
    (ha : α ∈ Icc (0:ℝ) (1/2)) (hc : 0 < c)
    (low : a • (1 : Register (n+3)) ≤
       c • band n α + (back B 1 - front 1 B)) :
    a ≤ 2*c*densityE α := by
  by_contra! h
  obtain ⟨d,hd⟩ := exists_nat_gt
    ((ends B + 2*c*((n+3)*densityE α + Real.sqrt 2 * α) - a)/(a-2*c*densityE α))
  rw [div_lt_iff₀ (sub_pos.mpr h)] at hd
  have h1 := transfer (n+2+d) hc (demand n d hB hc.le low)
  have h2 := (cut_bounds ha (by omega : n+2+d+1 ≠ 0)).1
  push_cast at h1 h2
  have h3 := mul_le_mul_of_nonneg_left
    (show cutE α (n+2+d+1) ≤ ((n:ℝ)+2+d+1)*densityE α + Real.sqrt 2 * α by
      linarith only [h2,sq_nonneg α]) (show 0 ≤ 2*c by positivity)
  linarith only [h1,h3,hd]

end
end Theory.KitaevBlock.Tilt
