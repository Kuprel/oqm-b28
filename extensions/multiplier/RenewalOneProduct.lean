import RenewalProjection

/-!
# The product of the two one-sided multipliers

For each pair of substitution terms, separate the ordinary disjoint
part from the strict crossing. The latter still has an infinite inner
product. Its matrix reduction uses the transitions of the two bases.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Galerkin Transfer Matrix
noncomputable section

variable {I J : Type} {n : ℕ} {r : ℝ} {u v : Series}
variable {p : I → Series} {q : J → Series}

def overlapTerm (n : ℕ) (r : ℝ) (p : I → Series) (q : J → Series)
    (u v : Series) (i : I × I) (j : J × J) :=
  strict (before n (post r (q j.2) v) (p i.1)) (after n (pre r (p i.2) u) (q j.1))

theorem actual_normal (hu : Stops n u) (hv : Stops n v) (r : ℝ) (p a q b : Series) :
    pair 1 (peel false p (post r b v)) (peel true (reflected q) (pre r a u)) =
    nodes n (branch n r v p b * branch n r u a q) := by
  rw [← split_reversed hv,along_one (hv.branch _ _ _),along_eq,branch_split hu]
  rfl

theorem pair_two (hu : Stops n u) (hv : Stops n v) (hr : r ≠ 0)
    (hp : ∀ i, Fast (p i)) (hq : ∀ j, Fast (q j))
    (Y : Matrix I I ℝ) (H : Matrix J J ℝ) (i : I × I) (j : J × J) :
    pair r (((leftPart p Y i).scaled r).act u) (((rightPart q H j).scaled r).act v) =
      Y i.2 i.1 * H j.2 j.1 * (normal n r p q u v (i.1,j.2) (i.2,j.1) +
        overlapTerm n r p q u v i j) := by
  rw [← pair_coord,scaled_left hu hr,scaled_right hv hr,scale_pair,pair_scale,
    meet (hp _) (hq _) (hu.pre _ _) (hv.post _ _),actual_normal hu hv,← _root_.mul_assoc]
  rfl

theorem Stops.weighted (hu : Stops n u) (r : ℝ) : Weighted r u := by
  have hh : Short n u := by
    intro w hw
    apply hu
    unfold depth at hw
    nlinarith
  exact hh.weighted r

variable [Fintype I] [Fintype J]

set_option maxHeartbeats 560000 in
theorem product_pair (hu : Stops n u) (hv : Stops n v) (hr : 1 < r)
    (hp : ∀ i, Fast (p i)) (hq : ∀ j, Fast (q j))
    (Y : Matrix I I ℝ) (H : Matrix J J ℝ) :
    pair r ((leftOp r p Y).act u) ((metric r q H).act v) =
      ∑ i : I × I, ∑ j : J × J, Y i.2 i.1 * H j.2 j.1 *
        (normal n r p q u v (i.1,j.2) (i.2,j.1) + overlapTerm n r p q u v i j) := by
  have hr0 : 0 < r := by linarith
  have hl (i : I × I) : Weighted r (((leftPart p Y i).scaled r).act u) :=
    (Term.regular (part_decay (z := leftPart p Y i) hr0 (hp i.2) margin_empty (hp i.1) margin_empty) hr).stay
      hr (hu.weighted r)
  have hb (j : J × J) : Weighted r (((rightPart q H j).scaled r).act v) :=
    (Term.regular (part_decay (z := rightPart q H j) hr0 margin_empty (hq j.2) margin_empty (hq j.1)) hr).stay
      hr (hv.weighted r)
  rw [leftOp,metric,act_sum,act_sum,mask_open,mask_open,mask_open,mask_open,pair_comm,
    pair_sum hr0.le (weighted_sum hr0.le hb _) hl]
  apply Finset.sum_congr rfl
  intro i _
  rw [pair_comm,pair_sum hr0.le (hl i) hb]
  exact Finset.sum_congr rfl (fun j _ => pair_two hu hv hr0.ne' hp hq Y H i j)

theorem product_move (hu : Stops n u) (hv : Stops n v) (hr : 1 < r)
    (hp : ∀ i, Fast (p i)) (hq : ∀ j, Fast (q j))
    (Y : Matrix I I ℝ) {H : Matrix J J ℝ} (hh : Hᵀ = H) :
    pair r v ((metric r q H).act ((leftOp r p Y).act u)) =
    pair r ((leftOp r p Y).act u) ((metric r q H).act v) := by
  have hr0 : 0 < r := by linarith
  have hl := (Transfer.Symbol.regular (left_decay hr0 p hp Y) hr).stay hr (hu.weighted r)
  have ht := Transfer.Symbol.regular (metric_decay hr0 q hq H) hr
  rw [pair_comm]
  exact ht.sym hr (metric_symmetric hr0.ne' q hh) hl (hv.weighted r)

end
end Theory.KitaevCut.Renewal.Ends
