import RenewalResponses

/-!
# Reducing a strict crossing to a finite bilinear form

The resulting entries are the correlations of two transition
responses with their empty terms removed.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem strict_comm (p q : Series) : strict p q = strict q p := by
  rw [strict,strict,pair_comm,_root_.mul_comm]

theorem strict_build {p : I → Series} {q : Series} (hp : ∀ i, Fast (p i))
    (hq : Fast q) (x : I → ℝ) :
    strict (build p x) q = ∑ i, x i * strict (p i) q := by
  have hh (i : I) := ((hp i).scaled (x i)).finite
  rw [strict,build,pair_comm,pair_sum (by norm_num) hq.finite hh,
    Finset.sum_apply,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pair_scale,Pi.smul_apply,smul_eq_mul,strict,pair_comm]
  ring

theorem strict_both {p : I → Series} {q : J → Series}
    (hp : ∀ i, Fast (p i)) (hq : ∀ j, Fast (q j)) (x : I → ℝ) (y : J → ℝ) :
    strict (build p x) (build q y) = ∑ i, ∑ j, strict (p i) (q j) * (x i * y j) := by
  have hh : Fast (build q y) := by
    classical
    unfold build
    suffices ∀ S : Finset J, Fast (∑ j ∈ S, y j • q j) from this _
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact Stops.fast (n := 0) (fun _ _ => rfl)
    | @insert j S hj ih =>
      rw [Finset.sum_insert hj]
      exact ((hq j).scaled _).add ih
  rw [strict_build hp hh]
  apply Finset.sum_congr rfl
  intro i _
  rw [strict_comm,strict_build hq (hp i),Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [strict_comm (q j)]; ring)

variable {u v : Series} {r : ℝ} {n : ℕ}

theorem before_match (hv : Stops n v) (r : ℝ) (p q : Series) :
    along n (post r q v) p = branch n r v p q [] := by
  rw [post,← adjoint_right (weighted_stop hv r),branch,letter,empty_mul]

theorem after_match (hu : Stops n u) (r : ℝ) (p q : Series) :
    along n (pre r p u) q = branch n r u p q [] := by
  rw [pre,← adjoint_left (weighted_stop hu r),branch,letter,empty_mul]

variable [DecidableEq I] [DecidableEq J] {a : Basis I} {b : Basis J}

def coupling (a : Basis I) (b : Basis J) (i : I) (j : J) (k : I) (l : J) :=
  strict (a.response true i k) (b.response false j l)

theorem overlap_entry (ha : a.Stable) (hb : b.Stable) (hu : Stops n u) (hv : Stops n v)
    (r : ℝ) (i : I × I) (j : J × J) :
    overlapTerm n r (a.col true) (b.col false) u v i j =
      ∑ k, ∑ l, coupling a b i.1 j.1 k l *
        patch n r (a.col true) (b.col false) u v (k,j.2) (i.2,l) := by
  rw [overlapTerm,a.before_col,b.after_col,strict_both (ha.response_fast _ _)
    (hb.response_fast _ _)]
  simp only [before_match hv,after_match hu]
  rfl

end
end Theory.KitaevCut.Renewal.Ends
