import InsetLinePair

/-!
# The correlations passing through a middle word

The closed case evaluates the correlation only at the empty word.
The open case concatenates the entire correlation with the input.
The resulting rows are precisely the last block of the chart.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section

variable {I J K H : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype H]
    {n : ℕ} {u : Series}

def passage (z : Bool) (p q c u : Series) (w : Word) :=
  if z then c [] * middleOf p q u w else middleOf (p ⋆ᵣ c) q u w

theorem passage_at (z : Bool) (p q c u : Series) :
    centerRead z p q c u = passage z p q c u [] := rfl

theorem further_eq (hu : Stops n u) (z : Bool) (p q k b c : Series) :
    further z p q k b c u u =
      useAt n z (fun w => (passage z p q c u w - passage true p q c u w) *
        middleOf k b u w) := by
  cases z
  · rw [further,ite_eq_right (by decide),seg hu,seg hu]
    rw [← smul_eq_mul,← map_smul,← map_sub]
    apply congrArg (useAt n false)
    funext w
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,passage,Bool.false_eq_true,↓reduceIte]
    ring
  · simp [further,use_closed]

theorem build_mul (p : I → Series) (x : I → ℝ) (v : Series) :
    build p x ⋆ᵣ v = build (fun i => p i ⋆ᵣ v) x :=
  build_linear (joinRight v) p x

namespace SideData

variable [DecidableEq K]
variable (s : SideData I K H) (b : Basis J)

def flow (z : Bool) (u : Series) (w : Word) (h : K) (i : I) (k : I × J) :=
  passage z (s.base.col true k.1) (b.col false k.2)
    (shiftRight s.base s.aux i h) u w

def train (D : Joint I J) (z : Bool) (u : Series) (w : Word) : Matrix K J ℝ :=
  Matrix.of fun h j => ∑ i, ∑ k, D (i,j) k * s.flow b z u w h i k

omit [Fintype H] in
theorem back_empty (s : SideData I K H) (h : K) (i : I) :
    shiftRight s.base s.aux i h [] = gram s.base s.aux i h :=
  trim_col _ _ _

omit [Fintype H] in
theorem train_closed (D : Joint I J) (u : Series) (w : Word) :
    s.train b D true u w = (gram s.base s.aux)ᵀ * effect D (cut s.base b u w) := by
  ext h j
  simp only [train,flow,passage,↓reduceIte,back_empty,Matrix.mul_apply,of_apply,
    transpose_apply,effect,cut,moment,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
    Finset.sum_congr rfl (fun _ _ => ?_)))
  ring

omit [Fintype H] in
theorem lift_extra (hu : Stops n u) (h : K) (f : Series) (w : Word) :
    middleOf (extra s.base s.aux s.Y h) f u w =
    ∑ i, ∑ k, s.Y i k * middleOf
      (s.base.col true k ⋆ᵣ shiftRight s.base s.aux i h) f u w := by
  simp only [extra,drive,push,build_mul,← left_read hu,map_sum,apply_build]
  rfl

omit [Fintype H] in
theorem train_open (hu : Stops n u) (U : Matrix J J ℝ) (w : Word) :
    s.train b (tensors s.Y U) false u w =
      moment (extra s.base s.aux s.Y) (b.col false) u w * Uᵀ := by
  ext h j
  simp only [train,flow,passage,Bool.false_eq_true,↓reduceIte,of_apply,tensors,
    Matrix.mul_apply,moment,transpose_apply,lift_extra s hu,Fintype.sum_prod_type,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
  ring

variable [DecidableEq J]
def wire (R : Joint K J) : Matrix (I × J) (K × J) ℝ :=
  Matrix.of fun x y => ∑ h, s.T x.1 h * (R-1) (y.1,y.2) (h,x.2)

end SideData
end
end Theory.KitaevCut.Inset.Ends.Line
