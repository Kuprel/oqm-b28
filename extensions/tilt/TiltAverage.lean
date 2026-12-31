import TiltLinks

/-!
# The exact sum of squares over all cuts of one ring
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

omit [NeZero N] in
theorem unitary_bound {A C : Register N} (U : unitary (Register N))
    (h : U.val * A = C * U.val) (ha : a • (1 : Register N) ≤ A * A) :
    a • (1 : Register N) ≤ C * C := by
  have hu : U.val * U.valᴴ = 1 := Unitary.coe_mul_star_self _
  have hm := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr ha)).mul_mul_conjTranspose_same U.val
  rw [mul_sub,sub_mul,← mul_assoc U.val A,h,mul_assoc C U.val A,h,
    mul_assoc C (C * U.val),mul_assoc C U.val U.valᴴ,hu,mul_one,
    mul_smul_comm,mul_one,smul_mul_assoc,hu] at hm
  exact sub_nonneg.mp (nonneg_iff_posSemidef.mpr hm)

theorem each_cut (α : ℝ) (i : Fin (n+3)) :
    (2*cutE α (n+3)) • (1 : Register (n+3)) ≤ removed α i * removed α i := by
  obtain ⟨U,h⟩ := translate_removed (Fin.last (n+2)) i α
  apply unitary_bound U h
  rw [remove_last]
  exact block_floor (n+2) α

def everyCut (N : ℕ) [NeZero N] (α : ℝ) : Register N :=
  ∑ i : Fin N, removed α i * removed α i

theorem all_cuts (n : ℕ) (α : ℝ) :
    (((n+3:ℕ):ℝ) * (2*cutE α (n+3))) • (1 : Register (n+3)) ≤ everyCut (n+3) α := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    each_cut α (n := n) i
  rw [Finset.sum_const, Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul] at h
  exact h

theorem cut_expand (hN : 2 ≤ N) (α : ℝ) (i : Fin N) :
    removed α i * removed α i =
    (charge N α * charge N α + α^2 • (1 : Register N)) -
      charge N α * (α • cube i) - (α • cube i) * charge N α := by
  rw [removed,sub_mul,mul_sub,mul_sub,smul_mul_smul_comm,cube_involution hN,sq]
  abel

theorem cut_sum (hN : 2 ≤ N) (α : ℝ) :
    everyCut N α =
      ((N:ℝ)-2) • (charge N α * charge N α) +
      (1-α) • bracket (charge N α) (bsum N) +
      ((N:ℝ)*α^2) • (1 : Register N) := by
  simp_rw [everyCut,cut_expand hN α]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
    split_all, Finset.sum_const, Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
    mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,bracket]
  module

end
end Theory.KitaevBlock.Tilt
