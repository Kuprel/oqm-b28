import InsetMinorScaled

/-!
# Error bounds in the two rectangular products and one Gram comparison
-/

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Inset.Machine.Minor
open Guard Matrix Finset
noncomputable section

variable {v : ListData}

theorem Accepted.nearE (h : Accepted v) (i : Y) (j : X) :
    |(v.delta * v.source - v.first) i j| ≤ 1 / 2^111 := by
  have eq : (v.delta * v.source - v.first) i j = scaled (timesE v i j) 218 := by
    rw [Matrix.sub_apply,h.calcE,timesE,ListData.first,of_apply]
    unfold scaled
    push_cast
    ring
  rw [eq]
  exact (scaled_bound (h.KE i j).1.2 218).trans (by norm_num)

theorem Accepted.nearF (h : Accepted v) (i : Y) (j : X) :
    |(v.target * v.first - v.second) i j| ≤ 1 / 2^111 := by
  have eq : (v.target * v.first - v.second) i j = scaled (timesF v i j) 208 := by
    rw [Matrix.sub_apply,h.calcF,timesF,ListData.second,of_apply]
    unfold scaled
    push_cast
    ring
  rw [eq]
  exact (scaled_bound (h.KE i j).2 208).trans (by norm_num)

def residue (v : ListData) : Matrix X X ℝ :=
  (0.05:ℝ)^2 • v.source - v.firstᵀ*v.second - v.factorᵀ*v.factor - (1/2^35:ℝ) • 1

theorem Accepted.nearC (h : Accepted v) (i j : X) :
    |residue v i j| ≤ 1/2^50 := by
  have eq : residue v i j = scaled (timesC v i j) 220 / 400 := by
    simp only [residue,Matrix.sub_apply,h.calcC,h.calcTW,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,timesC,ListData.source,of_apply,Fin.val_inj,scaled]
    split <;> push_cast <;> ring
  rw [eq,abs_div,abs_of_pos (by norm_num : (0:ℝ)<400)]
  exact (div_le_div_of_nonneg_right
    (scaled_bound ((h.first i).2 j j.isLt) 220) (by norm_num : (0:ℝ) ≤ 400)).trans
    (by norm_num)

end
end Theory.KitaevCut.Inset.Machine.Minor
