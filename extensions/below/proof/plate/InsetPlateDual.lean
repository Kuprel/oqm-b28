import InsetPlateWall

/-!
# A dual lower estimate for a lifted boundary

The comparison vector is arbitrary, and so are the two multipliers.
A small piece of the positive storage inequality stays on the original
vector to absorb the error in the stationarity equation.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix Ends.Basis Machine.Iron
noncomputable section
variable {I J K H : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype H]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq H]

def shortened (Q : Matrix J J ℝ) := Q - (1/2^60 : ℝ) • (1 : Matrix J J ℝ)

omit [Fintype J] in
theorem shorten_pos {Q : Matrix J J ℝ} (h : Safely Q) {b : ℝ} (hb : 1/4 ≤ b) :
    (shortened (b • Q)).PosSemidef := by
  have hk : 0 ≤ b * guardRate - 1/2^60 := by
    unfold guardRate
    linarith only [hb]
  have hm := Matrix.PosSemidef.add (Matrix.PosSemidef.smul h (show 0 ≤ b by linarith))
    (Matrix.PosSemidef.smul (Matrix.PosSemidef.one (n := J) (R := ℝ)) hk)
  rwa [smul_sub,smul_smul,sub_smul,sub_add_sub_cancel] at hm

omit [Fintype J] in
theorem shorten_one {Q : Matrix J J ℝ} (h : Safely Q) : (shortened Q).PosSemidef := by
  simpa only [one_smul] using shorten_pos h (b := 1) (by norm_num)

omit [Fintype I] [DecidableEq I] in
theorem realSymm {Q : Matrix I I ℝ} (h : Q.PosSemidef) : Qᵀ = Q :=
  (conjTranspose_eq_transpose_of_trivial Q).symm.trans h.isHermitian.eq

theorem trial_cost {D : Matrix I I ℝ} {Q : Matrix J J ℝ}
    (hd : Safely D) (hq : (shortened Q).PosSemidef)
    (X W : Matrix I J ℝ) :
    2 * innerM (D*W*shortened Q) X - innerM (D*W*shortened Q) W +
        1/2^109 * innerM X X ≤ box D Q X := by
  have ht := box_nn hd.psd hq (X-W)
  rw [box_shift _ _ _ _ (realSymm hd.psd) (realSymm hq),box_linear D _ W,
    shortened,box_sub_right,box_scalar_right] at ht
  have hk := box_nn (P := D - guardRate • 1) hd (Matrix.PosSemidef.one (n := J)) X
  rw [box_sub_left,box_scalar_left,box_linear (1 : Matrix I I ℝ),Matrix.one_mul,Matrix.mul_one,
    guardRate] at hk
  unfold shortened
  linarith only [ht,hk]

def backMap (a : Basis I) (b : Basis J) (P : Matrix I J ℝ) :=
  (1-a.initial*a.read)ᵀ * P * b.ports.root -
    (a.trans false)ᵀ * P * b.ports.child false -
    (a.trans true)ᵀ * P * b.ports.child true

theorem backMap_rule (a : Basis I) (b : Basis J) (P : Matrix I J ℝ)
    (X : Matrix I (Extra J) ℝ) :
    innerM (backMap a b P) X = innerM P (relation a b X) := by
  have eq (A : Matrix I I ℝ) (R : Matrix J (Extra J) ℝ) :
      innerM (Aᵀ * P * R) X = innerM P (A * (X * Rᵀ)) := by
    rw [inner_left A,inner_right Rᵀ,transpose_transpose]
  rw [backMap,inner_diff,inner_diff,eq,eq,eq,relation]
  have hs (A B : Matrix I J ℝ) : innerM P (A-B) = innerM P A - innerM P B := by
    rw [inner_comm P (A-B),inner_diff,inner_comm A P,inner_comm B P]
  rw [hs,hs]

def station (a : Basis I) (b : Basis J) (R : Matrix K I ℝ) (P : Matrix I J ℝ)
    (M : Matrix K (Extra J) ℝ) (G E : Matrix I (Extra J) ℝ) :=
  E + (1/2:ℝ) • G - backMap a b P - Rᵀ*M

omit [DecidableEq K] in
theorem station_rule {a : Basis I} {b : Basis J} {R : Matrix K I ℝ} (P : Matrix I J ℝ)
    (M : Matrix K (Extra J) ℝ) (G E X : Matrix I (Extra J) ℝ)
    (C : Matrix K (Extra J) ℝ) (hz : relation a b X = 0) (hl : R*X = C) :
    2 * innerM E X + innerM G X =
      2 * innerM (station a b R P M G E) X + 2 * innerM M C := by
  rw [station,inner_diff,inner_diff,inner_sum,inner_scale,backMap_rule,hz,inner_zero,
    ← inner_left,hl]
  ring

end
end Theory.KitaevCut.Inset.Ends.Line
