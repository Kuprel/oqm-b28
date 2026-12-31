import TiltAverage

/-!
# Controlling the anticommutator by a square of two charges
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

open scoped Fin.CommRing
variable {N : ℕ} [NeZero N]

theorem square_identity (hN : 2 ≤ N) (α t : ℝ) :
    t • everyCut N α + (1-α) •
      ((charge N α - t • bsum N) * (charge N α - t • bsum N)) =
    (t*((N:ℝ)-2)+(1-α)) • (charge N α * charge N α) +
      ((N:ℝ)*(t*α^2+(1-α)*t^2)) • (1 : Register N) := by
  have hb : bsum N * bsum N = (N:ℝ) • (1 : Register N) := by
    rw [bsum_sq,← Complex.coe_smul]
    push_cast
    rfl
  rw [cut_sum hN,bracket,sub_mul,mul_sub,mul_sub,smul_mul_smul_comm,hb]
  simp only [smul_mul_assoc,mul_smul_comm]
  module

theorem scaled_floor (n : ℕ) (ha : α ∈ Icc (0:ℝ) (1/2)) (ht : 0 ≤ t) :
    (t*(((n+3:ℕ):ℝ) * (2*cutE α (n+3))) -
      ((n+3:ℕ):ℝ)*(t*α^2+(1-α)*t^2)) • (1 : Register (n+3)) ≤
    (t*(((n+3:ℕ):ℝ)-2)+(1-α)) • (charge (n+3) α * charge (n+3) α) := by
  have hr : (charge (n+3) α - t • bsum (n+3))ᴴ =
      charge (n+3) α - t • bsum (n+3) := by
    rw [conjTranspose_sub,charge_herm (by omega),conjTranspose_smul,star_trivial,bsum_herm]
  rw [sub_smul,sub_le_iff_le_add,← square_identity (by omega),← smul_smul]
  exact (smul_le_smul_of_nonneg_left (all_cuts n α) ht).trans
    (le_add_of_nonneg_right (smul_nonneg (by linarith [ha.2]) (square_nonneg hr)))

theorem ring_transfer (n : ℕ) (hc : 0 < c)
    (h : a • (1 : Register (n+3)) ≤ c • (charge (n+3) α * charge (n+3) α)) :
    a ≤ 2*c*ringE α n := by
  have hh := smul_le_smul_of_nonneg_left h (show 0 ≤ 1/(2*c) by positivity)
  rw [smul_smul,smul_smul,show 1/(2*c)*c = 1/2 by field_simp] at hh
  have he : energy (charge (n+3) α) =
      (1/2 : ℝ) • (charge (n+3) α * charge (n+3) α) := by
    rw [energy, ← Complex.coe_smul (1/2 : ℝ), Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
  have hl : 1/(2*c)*a ≤ ringE α n := by
    obtain ⟨_, ψ, hv, heig⟩ := ring_bottom α n
    apply eigen_ge _ hv heig
    rw [Complex.coe_smul, ← nonneg_iff_posSemidef, sub_nonneg, he]
    exact hh
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity : 0 < 2*c)] at hl
  linarith only [hl]

theorem reverse_aux (n : ℕ) (ha : α ∈ Icc (0:ℝ) (1/2)) (ht : 0 ≤ t) :
    t*(((n+3:ℕ):ℝ) * (2*cutE α (n+3))) -
      ((n+3:ℕ):ℝ)*(t*α^2+(1-α)*t^2) ≤
    2*(t*(((n+3:ℕ):ℝ)-2)+(1-α))*ringE α n := by
  have hn : 0 ≤ ((n+3:ℕ):ℝ)-2 := by push_cast; linarith
  have hp : 0 < 1-α := by linarith [ha.2]
  exact ring_transfer n (by positivity) (scaled_floor n ha ht)

end
end Theory.KitaevBlock.Tilt
