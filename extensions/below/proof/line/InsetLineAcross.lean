import InsetLineFlow

/-!
# Substitutions extending beyond a prefix

The same matrix of moments occurs in two places. The difference of its
two versions accounts for stripping a nonempty part of the middle. The
value at the root accounts for reaching into the opposite end.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section

variable {I J K H : Type} [Fintype I] [Fintype J] [Fintype K]
    {n : ℕ} {u : Series}

theorem weigh_rows (D : Joint I J) (F : K → I → (I × J) → ℝ) (X : Matrix K J ℝ) :
    weigh D (fun i k => ∑ h, F h i.1 k * X h i.2) =
    innerM (Matrix.of fun h j => ∑ i, ∑ k, D (i,j) k * F h i k) X := by
  change ∑ y, ∑ k, D y k * ∑ h, F h y.1 k * X h y.2 = _
  simp only [Finset.mul_sum,innerM,of_apply,Finset.sum_mul,_root_.mul_assoc]
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [Fintype.sum_prod_type,Finset.sum_comm]

theorem weigh_through (D : Joint I J) (F : K → I → (I × J) → ℝ)
    (R : Joint K J) (X : Matrix K J ℝ) :
    weigh D (fun i k => ∑ g, ∑ h, ∑ l, R (h,i.2) (g,l) * (F h i.1 k * X g l)) =
    innerM (Matrix.of fun h j => ∑ i, ∑ k, D (i,j) k * F h i k) (effect R X) := by
  rw [← weigh_rows]
  apply congrArg (weigh D)
  funext i k
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  simp only [effect,of_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
  ring

theorem weigh_later (D : Joint I J) (F G : K → I → (I × J) → ℝ) (X : Matrix K J ℝ) :
    weigh D (fun i k => ∑ h, (F h i.1 k - G h i.1 k) * X h i.2) =
    innerM ((Matrix.of fun h j => ∑ i, ∑ k, D (i,j) k * F h i k) -
      (Matrix.of fun h j => ∑ i, ∑ k, D (i,j) k * G h i k)) X := by
  rw [weigh_rows D (fun h i k => F h i k - G h i k)]
  congr 1
  ext
  simp only [Matrix.sub_apply,of_apply,_root_.mul_sub,Finset.sum_sub_distrib]

theorem use_sum (n : ℕ) (z : Bool) (f : I → Word → ℝ) :
    (∑ i, useAt n z (f i)) = useAt n z (fun w => ∑ i, f i w) := by
  rw [← map_sum]
  congr 1
  funext w
  rw [Finset.sum_apply]

namespace SideData
variable [DecidableEq K]
variable (s : SideData I K H) (b : Basis J)

def later (z : Bool) (u : Series) (i k : I × J) :=
  ∑ h, further z (s.base.col true k.1) (b.col false k.2)
    (feed s.base s.T h) (b.col false i.2) (shiftRight s.base s.aux i.1 h) u u

omit [Fintype K] [DecidableEq K] in
theorem feed_eq (hu : Stops n u) (w : Word) :
    moment (feed s.base s.T) (b.col false) u w = s.Tᵀ * cut s.base b u w :=
  left_push hu _ _ _ _

theorem later_eq (hu : Stops n u) (D : Joint I J) (z : Bool) :
    weigh D (s.later b z u) = useAt n z (fun w =>
      innerM (s.train b D z u w - s.train b D true u w) (s.Tᵀ * cut s.base b u w)) := by
  have e (i k : I × J) : s.later b z u i k =
      useAt n z (fun w => ∑ h, (s.flow b z u w h i.1 k - s.flow b true u w h i.1 k) *
        moment (feed s.base s.T) (b.col false) u w h i.2) := by
    rw [later,← use_sum n z (fun h w =>
      (s.flow b z u w h i.1 k - s.flow b true u w h i.1 k) *
        moment (feed s.base s.T) (b.col false) u w h i.2)]
    exact Finset.sum_congr rfl (fun h _ => further_eq hu z _ _ _ _ _)
  rw [show s.later b z u = _ from funext (fun i => funext (e i))]
  rw [weigh_use]
  apply congrArg (useAt n z)
  funext w
  rw [← s.feed_eq b hu]
  exact weigh_later D (s.flow b z u w) (s.flow b true u w) _

variable [DecidableEq J]

def across (R : Joint K J) (z : Bool) (u : Series) (i k : I × J) :=
  ∑ g, crossRead R z (changeSeed s.base s.aux i.1) b g i.2
    (s.base.col true k.1) (b.col false k.2) (feed s.base s.T g) u u

theorem across_eq (hu : Stops n u) (D : Joint I J) (R : Joint K J) (z : Bool) :
    weigh D (s.across b R z u) = innerM (s.train b D z u [])
      (effect (R-1) (s.Tᵀ * cut s.base b u [])) := by
  rw [← s.feed_eq b hu]
  unfold across
  simp only [crossRead,changeSeed_col,passage_at]
  exact weigh_through D (s.flow b z u []) (R-1)
    (moment (feed s.base s.T) (b.col false) u [])

end SideData
end
end Theory.KitaevCut.Inset.Ends.Line
