import InsetPlateRaw

/-!
# The linear coefficients from both storage terms

The scalar β multiplying the second contribution cancels the inverse
factor in the definition of the secondary cost. In both formulas the
large matrix now occurs only once outside the storage square.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Theory.KitaevCut.Inset.Ends.Line.SideData
open Matrix
noncomputable section
variable {I J K H : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype H]
    {s : SideData I K H} {b : Basis J} {c : Triple I J} {X : Triple H J}

def firstDir (s : SideData I K H) (c : Triple I J) (Z : Matrix I I ℝ) (β γ : ℝ) :=
  s.stripCost c true + (4:ℝ) • s.vacDir c -
    β • (s.route.lowᵀ*(Z*c.x)) - γ • (s.route.lowᵀ*(s.vac*c.x))

def lastDir (s : SideData I K H) (c : Triple I J) (β : ℝ) :=
  β • (s.route.lowᵀ*(s.Y*c.x)) + s.stripCost c false

variable [DecidableEq H] [DecidableEq J] {V : Matrix J J ℝ}

theorem Lift.first_dir (h : s.Lift b c X) (hv : Vᵀ = V) (Z : Matrix I I ℝ) (β γ : ℝ) :
    box (s.primary Z β γ) V X.x = innerM (s.firstDir c Z β γ * V) X.x := by
  simp only [primary,raised,box_sub_left,box_add_left,box_scalar_left,h.raw_eq hv,h.delta_eq,
    box_follow,h.root,firstDir,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,
    inner_diff,inner_sum,inner_scale]

theorem Lift.last_dir (h : s.Lift b c X) (hv : Vᵀ = V) {β : ℝ} (hβ : β ≠ 0) :
    β * box (s.secondary β) V X.x = innerM (s.lastDir c β * V) X.x := by
  rw [secondary,box_add_left,box_scalar_left,h.raw_eq hv,box_follow,h.root,
    _root_.mul_add,← _root_.mul_assoc,mul_inv_cancel₀ hβ,_root_.one_mul]
  simp only [lastDir,Matrix.add_mul,Matrix.smul_mul,inner_sum,inner_scale]

variable [DecidableEq K]

def crossingDir (s : SideData I K H) (b : Basis J) (x : Matrix I J ℝ) :=
  effect (mixedInverse s.aux b-1) (s.Tᵀ*x)

def gradient (s : SideData I K H) (b : Basis J) (U V : Matrix J J ℝ)
    (x g : Matrix I J ℝ) (F : Matrix H J ℝ) :=
  F*V + s.route.frontᵀ*g + s.route.rearᵀ*(s.crossingDir b x * U)

def center (s : SideData I K H) (b : Basis J) (x g : Matrix I J ℝ) :=
  innerM ((gram s.base s.aux)ᵀ*g) (s.crossingDir b x)

omit [DecidableEq H] in
theorem combine (s : SideData I K H) (b : Basis J) (U V : Matrix J J ℝ)
    (x g : Matrix I J ℝ) (F W : Matrix H J ℝ) :
    innerM (F*V) W + s.contact (mixedInverse s.aux b) U x W +
      s.fixed (mixedInverse s.aux b) x g W =
    innerM (s.gradient b U V x g F) W + s.center b x g := by
  rw [contact,fixed,move_right Uᵀ,transpose_transpose,inner_comm (s.route.rear*W),inner_left,
    inner_left s.route.front]
  simp only [gradient,crossingDir,center,inner_sum]
  abel

end
end Theory.KitaevCut.Inset.Ends.Line.SideData
