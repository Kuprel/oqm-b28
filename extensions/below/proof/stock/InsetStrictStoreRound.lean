import InsetStrictStoreModel
import InsetStrictZeroApprox

/-!
# Moving the initial row and the two zero-run controls to a common scale
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open Matrix Guard
noncomputable section

def eps : ℝ := 12766/100000
def full (x : ℤ) : ℝ := (x:ℝ)/2^232
def twice (x : ℤ) : ℝ := (x:ℝ)/2^464

def trial (d : Source) (n : ℕ) : Values n where
  a i := full (a d i)
  b i := full (b d i)
  p i := full (p d i)
  q i := full (q d i)
  u i := twice (u d i)
  v i := twice (v d i)
  w i := twice (w d i)
  T b i j := d.s.trans n b i j

theorem div_bound {x y : ℤ} (hy : 0 < y) :
    |(x:ℝ) / y - ((x / y : ℤ):ℝ)| ≤ 1 := by
  have h : (0:ℝ) < y := by exact_mod_cast hy
  have lo : (↑(x/y):ℝ) * y ≤ x := by
    exact_mod_cast Int.ediv_mul_le x hy.ne'
  have up : (x:ℝ) < (↑(x/y)+1:ℝ) * y := by
    exact_mod_cast (Int.ediv_lt_iff_lt_mul hy).mp (show x/y < x/y+1 by omega)
  rw [abs_le]
  constructor
  · exact (le_sub_iff_add_le.mpr ((le_div_iff₀ h).mpr (by linarith)))
  · exact sub_le_iff_le_add.mpr ((div_le_iff₀ h).mpr (by linarith))

theorem round_bound {x y : ℤ} {r : ℝ} (hy : 0 < y)
    (he : r = ((x:ℝ)/y)/2^160) : |r - real (x/y)| ≤ 1/2^160 := by
  rw [he,real,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^160)]
  exact div_le_div_of_nonneg_right (div_bound hy) (by positivity)

variable {d : Source} {n : ℕ}

theorem trial_a (hc : StrictRun.Checked d.s n d.t) (i : Fin n) :
    |d.s.head n eps i - (trial d n).a i| ≤ 1/2^232 := by
  have hp : 0 < 200000*d.t.mass := mul_pos (by decide) hc.pos
  have hq : (0:ℝ) < d.t.mass := by exact_mod_cast hc.pos
  let y := 12766 * 2^316 * d.s.selected d.s.initial i
  have h₀ : d.s.head n eps i = (y:ℝ) / (↑(200000*d.t.mass:ℤ)) / 2^232 := by
    rw [Dyadic.Data.head,Pi.smul_apply,smul_eq_mul,Dyadic.Data.dot_eq,hc.mass]
    simp only [Dyadic.Data.u,eps,y]
    push_cast
    field_simp
    ring
  rw [h₀]
  change |(y:ℝ) / (↑(200000*d.t.mass:ℤ)) / 2^232 -
    (↑(y/(200000*d.t.mass)):ℝ) / 2^232| ≤ _
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^232)]
  exact div_le_div_of_nonneg_right (div_bound hp) (by positivity)

theorem trial_b (d : Source) (i : Fin n) :
    (trial d n).b i = d.s.v n i := by
  simp only [trial,full,b,Dyadic.Data.v]
  push_cast
  ring

theorem trans_eq (d : Source) (b : Bool) (i j : Fin n) :
    d.s.trans n b i j =
    if (d.s.odd i ^^ d.s.odd j) = b then full (trans d i j) else 0 := by
  rw [Dyadic.Data.trans,Matrix.of_apply]
  split
  · unfold full trans
    push_cast
    ring
  · rfl

theorem change_eq (d : Source) (i j : Fin n) :
    full (change d i j) = d.s.trans n true i j := by
  rw [trans_eq]
  cases h : d.s.odd i <;> cases k : d.s.odd j <;> simp [change,h,k,full]

theorem change_abs (d : Source) (i j : Fin n) : |d.s.trans n true i j| ≤ 2048 := by
  rw [Dyadic.Data.trans,Matrix.of_apply]
  split
  · rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^84),← Int.cast_abs,
      div_le_iff₀ (by positivity)]
    suffices |Dyadic.digit (d.s.rows i) j| ≤ 2048 * 2^84 by exact_mod_cast this
    unfold Dyadic.digit
    rw [abs_le]
    omega
  · norm_num

end
end Theory.KitaevCut.Inset.Machine.StrictStorage
