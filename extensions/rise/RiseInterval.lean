import RiseBound

/-!
# The interval from 0.46013 to 0.460135

Check the left endpoint directly and the right endpoint using its
own Gram factor. Both tests use the same local witness.
-/
set_option autoImplicit false
namespace Theory.KitaevBatch.Advance
open Matrix Set ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
  KitaevBound KitaevLimit KitaevBlock
open KitaevReduced (odd even reducedCharge Reduced witness full_test admissible boundary_herm)
open KitaevSpin (DensityBound of_tests)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Qubit (σz)
open private Theory.KitaevBatch.entry_witness from Sound
noncomputable section

variable {n : ℕ} {p : Layout} {w : Witness} {a b : Endpoint} {g : Columns} {c : Cache}

def correction (X Y : Register n) :=
  (3/2 : ℝ) • Y + (-1/2 : ℝ) • X

theorem charge_step (n : ℕ) :
    reducedCharge n 0.460135 =
      (3/2 : ℝ) • reducedCharge n 0.46013 +
      (-1/2 : ℝ) • reducedCharge n 0.46012 := by
  have h := KitaevCheck.block_affine n (x := 0.46013) (y := 0.46012) (α := 0.460135)
    (u := 3/2) (v := -1/2) (by norm_num) (by norm_num)
  unfold reducedCharge
  rw [h]
  module

theorem correction_even (X Y : Register n) :
    even (correction X Y) = correction (even X) (even Y) := by
  ext i j
  simp only [correction, KitaevReduced.even_entry, Matrix.add_apply, Matrix.smul_apply,
    Complex.real_smul]
  ring

theorem op_step (D : Register (n+2)) (S X Y : Register (n+1)) :
    (3 : ℝ) • op n 0.46013 D S Y - op n 0.46012 D S X =
      (2 : ℝ) • op n 0.460135 D S (correction X Y) := by
  unfold op
  rw [charge_step, bracket_add, bracket_scale, bracket_scale, correction_even]
  unfold correction
  rw [front_add, front_smul, front_smul]
  module

theorem next_endpoint (hn : n+2 ≤ 13)
    (hp : layoutTest (n+2) p = true) (hw : every (witnessRow (n+2) p w) (2^(n+2)) = true)
    (hb : every (endpointRow (n+2) p w b 46013) (2^(n+2)) = true)
    (hg : g.valid (2^(n+2)) = true) (hc : c = g.cache)
    (hr : every (row (n+2) p w a b c) (2^(n+2)) = true) :
    Reduced 0.460135 (sym (U n w)) (sym (matrix (n+1) w.s))
      (sym (correction (matrix (n+1) a.b) (matrix (n+1) b.b))) := by
  have hd : 2^(n+2) ≤ 8192 := Nat.pow_le_pow_right (by decide) hn
  have hl := lower hd (surplus_nonneg _ _ _ _ _ _) (form_bound hn hp hw hb hg hc hr)
  unfold diff target at hl
  rw [op_step, sym_scale, sym_op, op, smul_smul] at hl
  rw [Reduced, U, sym_sub, sym_odd, sub_add_cancel, ← sub_nonneg]
  exact le_of_smul_le_smul_left (by rw [smul_zero]; exact hl)
    (show (0 : ℝ) < 2 * 100000 by norm_num)

theorem interval (hn : n+2 ≤ 13)
    (hp : layoutTest (n+2) p = true) (hw : every (witnessRow (n+2) p w) (2^(n+2)) = true)
    (hv : b.g.valid (2^(n+2)) = true)
    (hb : every (endpointRow (n+2) p w b 46013) (2^(n+2)) = true)
    (hg : g.valid (2^(n+2)) = true) (hc : c = g.cache)
    (hr : every (row (n+2) p w a b c) (2^(n+2)) = true) :
    DensityBound 0.46013 0.460135 := by
  have hh₀ : (head (n+1))ᴴ = head (n+1) := by rw [head, front_star, sx_herm, conjTranspose_one]
  have h1 := sym_anti (KitaevReduced.parity_herm _) (U_parity hp hw)
  have h2 := sym_anti hh₀ (U_head hp hw)
  exact of_tests (n := n+3) (by omega) (admissible (sym_herm _) h1 h2 (sym_herm _))
    (Theory.KitaevBatch.entry_witness (fixed (by omega) hw))
    (boundary_herm 0.46013 (sym_herm _) (sym_herm _))
    (boundary_herm 0.460135 (sym_herm _) (sym_herm _))
    (full_test (sym_herm _) h1 h2 (endpoint hn (by decide) (by decide) hp hw hv hb (by norm_num)))
    (full_test (sym_herm _) h1 h2 (next_endpoint hn hp hw hb hg hc hr))
    (by norm_num) (by norm_num) (by norm_num)

end
end Theory.KitaevBatch.Advance
