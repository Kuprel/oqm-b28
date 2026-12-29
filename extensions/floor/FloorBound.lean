import FloorRow
import Sound

/-!
# A second local matrix test by extrapolation

The tested rows agree with an ordinary integer Gram product up to the
same field tolerance as the original tests. A larger scale permits a smaller
diagonal reserve. The proof checks the two new constants together.
-/
set_option autoImplicit false
namespace Theory.KitaevBatch.Next

open Matrix Set ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
  KitaevBound KitaevLimit KitaevBlock
open KitaevCheck (idx idx_lt)
open KitaevReduced (odd even reducedCharge Reduced)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Qubit (σz)
noncomputable section

variable {n m i j : ℕ} {p : Layout} {w : Witness} {a b : Endpoint} {g : Columns} {c : Cache}

theorem bonus_range (m : ℕ) (p : Layout) (w : Witness) (a b : Endpoint) (c : Cache) (i : ℕ) :
    0 ≤ bonus m p w a b c i ∧ bonus m p w a b c i ≤ 4*(tol : ℤ) := by
  unfold bonus offset
  split
  · omega
  split <;> omega

theorem residual_bound (hm : 2 ≤ m) (hm' : m ≤ 13)
    (hp : layoutTest m p = true) (hw : every (witnessRow m p w) (2^m) = true)
    (hb : every (endpointRow m p w b 46010) (2^m) = true)
    (hg : g.valid (2^m) = true) (hc : c = g.cache)
    (hr : every (row m p w a b c) (2^m) = true)
    (hi : i < 2^m) (hj : j < 2^m) :
    (stepScale * (4 * raw m w b 46010 i j - raw m w a 46001 i j +
      (if j = i then addBack else 0))
      - gram (2^m) g i j - (if j = i then bonus m p w a b c i else 0)).natAbs ≤ tol := by
  subst c
  have hd : 2^m ≤ 8192 := Nat.pow_le_pow_right (by decide) hm'
  have h := fixed (by omega) hw
  have h₁ : ∀ k < 2^(m-1), Good (2^(m-1)) (a.b k) := by
    intro k hk
    have u := every_spec.mp hr (2*k) (by have := dbl (show 1 ≤ m by omega); omega)
    rw [row, Bool.and_eq_true, Nat.mul_div_cancel_left _ (by decide)] at u
    exact good u.1
  have h₂ := endpoint_good (by omega) hb
  have hh := every_spec.mp hr i hi
  rw [row, Bool.and_eq_true] at hh
  have hz := hh.2
  have hx : quickProduct (2^m) g.cache i = product (2^m) g i := rfl
  rw [wideResidual, diag_eq hi, hx, terms_eq hm hp h h₂ hi, terms_eq hm hp h h₁ hi, product_eq hd hg hi,
    diag_eq hi, ← enc_mul, ← enc_sub, ← enc_add, ← enc_mul, ← enc_sub, ← enc_sub] at hz
  refine near_spec hz ?_ j hj
  intro k hk
  have ha₁ := raw_bound hm hm' (t := 46001) (by decide) (by decide) hp h h₁ hi hk
  have hb₁ := raw_bound hm hm' (t := 46010) (by decide) (by decide) hp h h₂ hi hk
  have hy := le_trans (gram_bound hg hi hk) (Nat.mul_le_mul_right _ hd)
  have ht := bonus_range m p w a b g.cache i
  unfold stepScale addBack radix tol bias at *
  split <;> omega

def diff (n : ℕ) (w : Witness) (a b : Endpoint) : Register (n+2) :=
  (4 : ℝ) • target n w b 0.4601 - target n w a 0.46001

def err {k : ℕ} (P G : Register k) :=
  (stepScale : ℝ) • (P - (kept : ℝ) • (1 : Register k)) - G*Gᴴ

def surplus (m : ℕ) (p : Layout) (w : Witness) (a b : Endpoint) (c : Cache) : Register m :=
  diagonal fun x => (bonus m p w a b c (idx x) : ℂ)

theorem surplus_nonneg (m : ℕ) (p : Layout) (w : Witness) (a b : Endpoint) (c : Cache) :
    0 ≤ surplus m p w a b c := by
  apply Matrix.nonneg_iff_posSemidef.mpr
  apply PosSemidef.diagonal
  intro x
  change (0 : ℂ) ≤ (bonus m p w a b c (idx x) : ℂ)
  exact Int.cast_nonneg (bonus_range m p w a b c (idx x)).1

theorem form_bound (hn : n+2 ≤ 13)
    (hp : layoutTest (n+2) p = true) (hw : every (witnessRow (n+2) p w) (2^(n+2)) = true)
    (hb : every (endpointRow (n+2) p w b 46010) (2^(n+2)) = true)
    (hg : g.valid (2^(n+2)) = true) (hc : c = g.cache)
    (hr : every (row (n+2) p w a b c) (2^(n+2)) = true) (x y : Bits (n+2)) :
    ‖(err (diff n w a b) (matrix (n+2) g.col)ᴴ - surplus (n+2) p w a b c) x y‖ ≤ (tol : ℝ) := by
  have h := residual_bound (by omega) hn hp hw hb hg hc hr (idx_lt x) (idx_lt y)
  have hz : ∀ z : ℤ, z.natAbs ≤ tol → ‖(z : ℂ)‖ ≤ (tol : ℝ) := by
    intro z e
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact Nat.cast_le.mpr e
  have hd : diff n w a b - (kept : ℝ) • 1 =
      (4 : ℝ) • (target n w b 0.4601 - (reserve : ℝ) • 1) -
        (target n w a 0.46001 - (reserve : ℝ) • 1) + (addBack : ℝ) • 1 := by
    unfold diff kept addBack reserve
    push_cast
    module
  rw [Matrix.sub_apply, surplus, diagonal_apply, err, hd, conjTranspose_conjTranspose, Matrix.sub_apply, Matrix.smul_apply, gram_entry,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    raw_entry hp _ _ (t := 46010) (by norm_num), raw_entry hp _ _ (t := 46001) (by norm_num),
    Complex.real_smul, Complex.real_smul, Complex.ofReal_intCast]
  have hxy : idx y = idx x ↔ x = y := by rw [(KitaevCheck.idx_inj _).eq_iff, eq_comm]
  have hh := hz _ h
  rw [Matrix.smul_apply, Matrix.one_apply, Complex.real_smul, Complex.ofReal_intCast]
  by_cases h₀ : x = y <;> simpa [hxy, h₀] using hh

theorem basic {P G : Register n} (hd : 2^n ≤ 8192)
    (hb : ∀ x y, ‖err P G x y‖ ≤ (tol : ℝ)) : 0 ≤ sym P := by
  have hs : sym (err P G) = err (sym P) G := by
    have h : (G*Gᴴ)ᴴ = G*Gᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [err, sym_sub, sym_scale, sym_sub, sym_scale, sym_eq conjTranspose_one,
      sym_eq h, err]
  refine KitaevCheck.gram_lower_of_error (G := G) (s := stepScale) (r := kept)
    (sym_herm P) (by norm_num [stepScale]) (Nat.cast_nonneg tol) ?_ ?_
  · apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Nat.cast_nonneg _))
    norm_num [stepScale, kept, tol]
  intro x y
  change ‖err (sym P) G x y‖ ≤ (tol : ℝ)
  rw [← hs, sym, Matrix.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
    Matrix.add_apply, conjTranspose_apply]
  have ht := norm_add_le (err P G x y) (star (err P G y x))
  rw [norm_star] at ht
  linarith [hb x y, hb y x]

theorem lower {P G T : Register n} (hd : 2^n ≤ 8192) (ht : 0 ≤ T)
    (hb : ∀ x y, ‖(err P G - T) x y‖ ≤ (tol : ℝ)) : 0 ≤ sym P := by
  have hs : 0 < (stepScale : ℝ) := by norm_num [stepScale]
  have he : err (P - (stepScale : ℝ)⁻¹ • T) G = err P G - T := by
    unfold err
    rw [sub_right_comm P, smul_sub, smul_inv_smul₀ (ne_of_gt hs), sub_right_comm]
  rw [← he] at hb
  have hh := basic hd hb
  rw [sym_sub, sym_scale, sym_eq (Matrix.nonneg_iff_posSemidef.mp ht).isHermitian] at hh
  exact le_trans (smul_nonneg (inv_nonneg.mpr hs.le) ht) (sub_nonneg.mp hh)

end
end Theory.KitaevBatch.Next
