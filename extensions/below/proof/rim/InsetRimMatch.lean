import InsetRimGrade

/-!
# Parity of correlations and of all coordinate selections
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Theory.KitaevCut.Inset.Ends.Line.Rim
open Matrix Machine.Iron.Coef Galerkin
noncomputable section
variable {I K W : Type}

theorem zero_pair {x y : ℝ} {u v : Series} (h : Pure x u) (g : Pure y v)
    (he : x ≠ y) : pair 1 u v = 0 := by
  unfold pair
  refine Eq.trans (b := ∑' _w : Word, (0:ℝ)) ?_ tsum_zero
  apply tsum_congr
  intro w
  by_cases hu : u w = 0
  · simp [coord,hu]
  by_cases hv : v w = 0
  · simp [coord,hv]
  have hp : sign w * u w = x * u w := congrFun h w
  have hq : sign w * v w = y * v w := congrFun g w
  exact (he ((mul_right_cancel₀ hu hp).symm.trans (mul_right_cancel₀ hv hq))).elim

variable [Fintype I] [Fintype K]

structure Clean (z : Spec I K) : Prop where
  valid : z.a.Valid
  main : Grading z.a
  extra : Grading z.b
  view : Graded z.a.tag z.b.tag true z.T
  cost : Graded z.a.tag z.a.tag z.l z.Y

variable {z : Spec I K}

theorem Clean.gram_grade (h : Clean z) :
    Graded z.a.tag z.b.tag false (gram z.a z.b) := by
  intro i j
  rw [show polarity false = 1 by rfl,one_mul]
  by_cases he : z.a.tag i = z.b.tag j
  · rw [he]
  have hh : gram z.a z.b i j = 0 :=
    zero_pair (h.main.pure true i) (h.extra.pure true j) he
  rw [hh]; simp

theorem Clean.U (h : Clean z) : Graded z.a.tag z.a.tag true z.U :=
  h.gram_grade.mm h.view.swap

theorem Clean.V (h : Clean z) : Graded z.b.tag z.a.tag z.l z.V := by
  simpa only [Bool.false_xor,Spec.V] using h.gram_grade.swap.mm h.cost

variable [DecidableEq I] [DecidableEq K]
namespace Spec
variable (z)

omit [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] in
theorem tag_slot (i : Fin (layers z.l)) (j : I) :
    z.tag (Sum.inl (i,j)) = polarity (layerOdd z.l i.val) * z.a.tag j := rfl

omit [Fintype I] [Fintype K] in
theorem pick_grade (j : ℕ) :
    Graded z.a.tag z.tag (layerOdd z.l j) (pick z.l j) := by
  rintro i (⟨t,v⟩|k)
  · rw [pick_entry]
    split
    · next h =>
        rw [← h.1,h.2,tag_slot,← _root_.mul_assoc,polarity_sq,one_mul]
    · simp
  · rw [pick_other]; simp

theorem low_grade : Graded z.a.tag z.tag false z.side.route.low :=
  z.pick_grade 0
theorem front_grade : Graded z.a.tag z.tag true z.side.route.front :=
  z.pick_grade 3
theorem ap_grade (d : Bool) : Graded z.a.tag z.tag d (z.side.route.ap d) := by
  cases d; exact z.pick_grade 1; exact z.pick_grade 2
theorem edge_grade (d : Bool) :
    Graded z.a.tag z.tag (d && z.l) (z.side.route.edge d) := by
  cases d; exact z.pick_grade 5; exact z.pick_grade 4
theorem rear_grade : Graded z.b.tag z.tag z.l z.side.route.rear := by
  rintro k (i|j)
  · simp [side,route,far]
  change _ * far z.l k (Sum.inr j : High z.l I K) =
    polarity z.l * (polarity z.l * z.b.tag j) * far z.l k (Sum.inr j : High z.l I K)
  rw [← _root_.mul_assoc,polarity_sq,one_mul]
  by_cases h : j=k <;> simp [h,far]

end Spec
end
end Theory.KitaevCut.Inset.Ends.Line.Rim
