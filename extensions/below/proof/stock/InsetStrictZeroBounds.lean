import InsetStrictZeroScale

/-!
# Explicit bounds on the two residuals
-/

set_option autoImplicit false
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.Inset.Machine.StrictRun
open Guard Matrix
noncomputable section

variable {s : Dyadic.Data} {n : ℕ} {t : Trial}

theorem abs_cast (x : ℤ) : ((x.natAbs:ℕ) : ℝ) = |(x : ℝ)| := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem from_count {x : ℤ} {m : ℕ} (h : x.natAbs ≤ m) :
    |(x : ℝ)| ≤ (m:ℝ) := by rw [← abs_cast];exact_mod_cast h

theorem scalar {x z : ℝ} (hp : 0 < z) (h : |x| ≤ 2^95*z) :
    |x/(2^316*z)| ≤ 1/2^221 := by
  rw [abs_div,abs_of_pos (mul_pos (by positivity) hp)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [h]

theorem Checked.mass_bd (h : Checked s n t) : (2:ℝ)^164 < t.mass := by
  have a := h.lower
  norm_num at a ⊢
  exact_mod_cast a

theorem Checked.d1 (h : Checked s n t) (i : Fin n) :
    |rowOp s n (approx n t.row) i - s.head n (12766/100000) i| ≤ 1/2^221 := by
  rw [h.row]
  have hm : 0 < (t.mass : ℝ) := by exact_mod_cast h.pos
  apply scalar (by positivity)
  have t₁ := from_count (h.tests i).1.1.1.1
  rw [Nat.cast_mul,Nat.cast_mul,abs_cast,abs_of_pos hm] at t₁
  norm_num at t₁ ⊢
  exact t₁

theorem Checked.d2 (h : Checked s n t) (i : Fin n) :
    |colOp s n (approx n t.col) i - s.v n i| ≤ 1/2^221 := by
  rw [column]
  have t₁ := from_count (h.tests i).1.1.1.2
  have a := scalar (x := (colError s n t i:ℝ)) (z := 1) (by norm_num)
    (by norm_num at t₁ ⊢;exact t₁)
  rwa [mul_one] at a

theorem Checked.vector (h : Checked s n t) (i : Fin n) :
    |approx n t.row i| ≤ 64 ∧ |approx n t.col i| ≤ 64 ∧
      |s.u n i| ≤ 1 ∧ |s.v n i| ≤ 1 := by
  have a := from_count (h.tests i).1.1.2
  have b := from_count (h.tests i).1.2
  have c := from_count (h.tests i).2.1
  have d := from_count (h.tests i).2.2
  simp only [approx,Dyadic.Data.u,Dyadic.Data.v,abs_div,abs_pow,abs_of_pos
    (show (0:ℝ)<2 by norm_num)]
  norm_num at a b c d ⊢
  exact ⟨by linarith only [a],by linarith only [b],by linarith only [c],by linarith only [d]⟩

end
end Theory.KitaevCut.Inset.Machine.StrictRun
