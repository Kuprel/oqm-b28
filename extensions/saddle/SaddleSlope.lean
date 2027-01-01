import SaddleContinuity

/-!
# Strict growth of the expected marked fraction
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Saddle
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {x y w d g M : ℝ} {l : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {u v : Vec n} {θ : ℝ}

def ink (n : ℕ) (t : ℝ) : Mat n :=
  (growth n t)⁻¹ • (t • realOf (PinRow.marked n))

def density (n : ℕ) (t : ℝ) := ray (mode n t) (ink n t)

theorem density_eq (n : ℕ) (t : ℝ) :
    density n t = t * marks (mode n t) / growth n t := by
  rw [density,ray,ink,smul_mulVec,smul_mulVec,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,inv_mul_eq_div,marks]

theorem density_cont (hn : 0 < n) (ht : 0 < t) : ContinuousAt (density n) t := by
  have h : Continuous (marks (n:=n)) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hm : ContinuousAt (fun x => marks (mode n x)) t :=
    h.continuousAt.comp (mode_cont hn ht)
  rw [show density n = _ from funext (density_eq n)]
  exact (continuousAt_id.mul hm).div (growth_cont hn ht) (growth_pos ht n).ne'

theorem density_pos (hn : 0 < n) (ht : 0 < t) : 0 < density n t := by
  rw [density_eq]
  exact div_pos (mul_pos ht (marks_pos hn ht (mode_good ht n))) (growth_pos ht n)

theorem density_lt (ht : 0 < t) (n : ℕ) : density n t < 1 := by
  rw [density_eq,div_lt_one (growth_pos ht n),← hit ht (mode_good ht n)]
  exact lt_add_of_pos_left _ (one_pos.trans_le (mass_ge (mode_good ht n)))

theorem density_increases (hn : 0 < n) (ha : 0 < a) (hab : a < b) :
    density n a < density n b := by
  have hb := ha.trans hab
  have hu := mode_good ha n
  have hv := mode_good hb n
  have hd := marks_order hab ha hu hv
  have hg := support ha hv.unit
  rw [← hit ha hu] at hg
  have hw : mass (mode n b) ≤ mass (mode n a) := by
    linarith only [hg,mul_le_mul_of_nonneg_left hd ha.le]
  have he := mul_lt_mul_of_pos_right hab (marks_pos hn ha hu)
  have hf := he.trans_le (mul_le_mul_of_nonneg_left hd hb.le)
  have hs := mul_lt_mul_of_pos_right hf (one_pos.trans_le (mass_ge hv))
  have hm := mul_le_mul_of_nonneg_left hw (mul_pos hb (marks_pos hn hb hv)).le
  rw [density_eq,density_eq,div_lt_div_iff₀ (growth_pos ha n) (growth_pos hb n),
    ← hit ha hu,← hit hb hv]
  linarith only [hs,hm]

end
end Theory.KitaevCut.Saddle
