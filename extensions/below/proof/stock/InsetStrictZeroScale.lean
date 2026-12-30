import InsetStrictZeroCoeffs
import InsetStrictZeroDual

/-!
# The integer defects represent the real zero-run equations
-/

set_option autoImplicit false
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.Inset.Machine.StrictRun
open Guard Matrix Finset
noncomputable section

variable {s : Dyadic.Data} {n : ℕ} {t : Trial}

def approx (n x : ℕ) : Coord n := fun i => (coeff x i : ℝ) / 2^232

theorem trans_zero (s : Dyadic.Data) (i j : Fin n) :
    s.trans n false i j = (zero s i j : ℝ)/2^84 := by
  simp only [Dyadic.Data.trans,Matrix.of_apply,zero]
  cases s.odd i <;> cases s.odd j <;> simp

theorem row_dot (s : Dyadic.Data) (x : ℕ) (i : Fin n) :
    (approx n x ᵥ* s.trans n false) i =
    (total (fun j => coeff x j * zero s j i) n : ℝ) / 2^316 := by
  rw [total_eq,← Fin.sum_univ_eq_sum_range]
  simp only [vecMul,dotProduct,approx,trans_zero,Int.cast_sum,Int.cast_mul,
    Finset.sum_div,div_mul_div_comm,← pow_add]

theorem col_dot (s : Dyadic.Data) (x : ℕ) (i : Fin n) :
    (s.trans n false *ᵥ approx n x) i =
    (total (fun j => zero s i j * coeff x j) n : ℝ) / 2^316 := by
  rw [total_eq,← Fin.sum_univ_eq_sum_range]
  simp only [mulVec,dotProduct,approx,trans_zero,Int.cast_sum,Int.cast_mul,
    Finset.sum_div,div_mul_div_comm,← pow_add]

theorem Checked.head (h : Checked s n t) (i : Fin n) :
    s.head n (12766/100000) i =
    (12766*2^84*(s.selected s.initial i:ℝ))/(200000*t.mass) := by
  rw [Dyadic.Data.head,Pi.smul_apply,smul_eq_mul,Dyadic.Data.dot_eq,h.mass,Dyadic.Data.u]
  have hm : 0 < (t.mass:ℝ) := by exact_mod_cast h.pos
  field_simp
  ring

theorem Checked.row (h : Checked s n t) (i : Fin n) :
    rowOp s n (approx n t.row) i - s.head n (12766/100000) i =
      (rowError s n t i:ℝ)/(2^316 * (200000*t.mass)) := by
  rw [row_apply,Pi.sub_apply,row_dot,h.head,approx,rowError]
  push_cast
  have hm : 0 < (t.mass:ℝ) := by exact_mod_cast h.pos
  field_simp
  ring

theorem column (s : Dyadic.Data) (t : Trial) (i : Fin n) :
    colOp s n (approx n t.col) i - s.v n i =
      (colError s n t i:ℝ)/2^316 := by
  rw [colOp,Pi.sub_apply,col_dot,Dyadic.Data.v,approx,colError]
  push_cast
  ring

end
end Theory.KitaevCut.Inset.Machine.StrictRun
