import RowsLimitLift

/-!
# Each admissible class has a fixed occupation count
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.RowsLimit
open KitaevCut UnsolvedTargets ConeLimit Single GreenLimit GreenRows
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {label : Survival.Config n → ι} {Z V A B : Matrix ι ι ℝ}

theorem marked_sum (label : Survival.Config n → ι) (x : Survival.Config n) :
    ∑ j, mark label x j = 1 := by
  simp [mark]

theorem sum_v (h : Rows label Z V) (x : Survival.Config n) :
    ∑ j, V (label x) j = ∑ i, z (x.1 i) := by
  simp only [h.v]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,marked_sum,marked_sum]
  unfold occ z
  split <;> norm_num

theorem fixed_amp (h : Rows label Z V) {x y : Survival.Config n}
    (he : label x = label y) : amp x.1 = amp y.1 := by
  apply amp_same
  rw [← sum_v h x,← sum_v h y,he]

theorem collapsed (h : Rows label Z V) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ mark label *ᵥ v = fun x => amp x.1 := by
  let r : ι → Survival.Config n := Function.surjInv h.onto
  have e : Function.RightInverse r label := Function.rightInverse_surjInv h.onto
  refine ⟨fun i => amp (r i).1, fun _ => amp_pos _, ?_⟩
  funext x
  simpa [mulVec,dotProduct,mark,ite_mul] using fixed_amp h (x := r (label x)) (y := x) (e _)

def lift (label : Survival.Config n → ι) (w : ι → ℝ) : Green.Vec n :=
  (count n^2 / 4) • extend (mark label *ᵥ w)

theorem lift_supported (label : Survival.Config n → ι) (w : ι → ℝ) :
    Green.Supported (lift label w) := by
  intro x hx
  rw [lift,Pi.smul_apply,extend_ok _ x hx,smul_zero]

theorem reduced_input (h : Rows label Z V) (ha : 0 < a) {v : ι → ℝ}
    (hv : mark label *ᵥ v = fun x => amp x.1)
    (he : pencil Z V (arg n a) * A = 1) :
    Green.op a n *ᵥ lift label (A *ᵥ v) = ((n+3:ℕ):ℝ) • product n := by
  apply lift_input ha
  rw [mulVec_mulVec,h.intertwine,mulVec_mulVec,Matrix.mul_assoc,← arg,he,Matrix.mul_one,hv]

end
end Theory.KitaevPauli.Ring.RowsLimit
