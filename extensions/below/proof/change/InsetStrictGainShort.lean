import InsetStrictGainMaps
import InsetStrictZeroApprox

/-!
# Control vectors for the smaller series

The starting vector of this series is used without normalization.
Consequently the mass used by the linear solver is the exact dot
product of the two supplied dyadic vectors, not ε/2.
-/
set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictGain.Short
open Guard StrictRun Matrix KitaevCheck

def defect (v : Short) (n i : ℕ) : ℤ :=
  2^84 * coeff v.r.row i - total (fun j => coeff v.r.row j * zero v.s j i) n -
    2^232 * v.s.selected v.s.initial i

def check (v : Short) (n i : ℕ) : Bool :=
  decide ((v.defect n i).natAbs ≤ 2^95) &&
  decide ((colError v.s n v.r i).natAbs ≤ 2^95)

structure Valid (v : Short) (n : ℕ) : Prop where
  mass : 0 < v.s.tally n
  tested : ∀ i < n, v.check n i = true

noncomputable section
variable {v : Short} {n : ℕ} {V : Proposal}

def weight (v : Short) (n : ℕ) := 2 * (v.s.u n ⬝ᵥ v.s.v n)

theorem Valid.head (hv : Valid v n) : v.s.head n (v.weight n) = v.s.u n := by
  have hz := (v.s.positive n hv.mass).ne'
  rw [Dyadic.Data.head,weight,div_self (by positivity),one_smul]

theorem Valid.row (hv : Valid v n) (i : Fin n) :
    rowOp v.s n (StrictRun.approx n v.r.row) i - v.s.head n (v.weight n) i =
      (v.defect n i:ℝ)/2^316 := by
  rw [hv.head,StrictRun.row_apply,Pi.sub_apply,row_dot,Dyadic.Data.u,StrictRun.approx,defect]
  push_cast
  ring

theorem Valid.bound (hv : Valid v n) (i : Fin n) :
    |(v.defect n i:ℝ)/2^316| ≤ 1/2^221 ∧
    |(colError v.s n v.r i:ℝ)/2^316| ≤ 1/2^221 := by
  have t := hv.tested i i.isLt
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at t
  have h {x : ℤ} (hc : x.natAbs ≤ 2^95) : |(x:ℝ)/2^316| ≤ 1/2^221 := by
    have s := from_count hc
    have a := scalar (x := (x:ℝ)) (z := 1) (by norm_num)
      (by norm_num at s ⊢;exact s)
    rwa [mul_one] at a
  exact ⟨h t.1,h t.2⟩

theorem Valid.row_close (hv : Valid v n) (h : Accepted v.s n V) (i : Fin n) :
    |StrictRun.P h (v.weight n) i - StrictRun.approx n v.r.row i| ≤ 1/2^180 := by
  let z := StrictRun.approx n v.r.row - StrictRun.P h (v.weight n)
  have hh (j : Fin n) : |rowOp v.s n z j| ≤ 1/2^221 := by
    unfold z
    rw [map_sub,Pi.sub_apply,row_eq,hv.row]
    exact (hv.bound j).1
  rw [abs_sub_comm]
  exact (inverse_bd h (by positivity : (0:ℝ) ≤ 1/2^221) (x := z) hh i).trans (by norm_num)

theorem Valid.col_close (hv : Valid v n) (h : Accepted v.s n V) (i : Fin n) :
    |StrictRun.Q h (v.weight n) i - StrictRun.approx n v.r.col i| ≤ 1/2^180 := by
  let z := StrictRun.approx n v.r.col - StrictRun.Q h (v.weight n)
  have eq : colOp v.s n z = colOp v.s n (StrictRun.approx n v.r.col) - colOp v.s n (StrictRun.Q h (v.weight n)) := by
    simp only [z,colOp,Matrix.mulVec_sub]
    abel
  have hh (j : Fin n) : |colOp v.s n z j| ≤ 1/2^221 := by
    rw [eq,Pi.sub_apply,col_eq,StrictRun.column]
    exact (hv.bound j).2
  rw [abs_sub_comm]
  exact (column_bd h (by positivity : (0:ℝ) ≤ 1/2^221) hh i).trans (by norm_num)

end
end Theory.KitaevCut.Inset.Machine.StrictGain.Short
