import InsetShellDiagonal

/-!
# The finite bases and the tested scaling weights
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Theory.KitaevCut.Inset.Machine.Shell
open Guard Ends Matrix Finset KitaevCheck
noncomputable section
variable {n : ℕ} {s : Side}

theorem total_cast (f : ℕ → ℤ) (n : ℕ) :
    (total f n : ℝ) = ∑ i : Fin n, (f i : ℝ) := by
  rw [total_eq,← Fin.sum_univ_eq_sum_range,Int.cast_sum]

theorem total2_cast (f : ℕ → ℕ → ℤ) (n : ℕ) :
    (total2 f n : ℝ) = ∑ i : Fin n, ∑ j : Fin n, (f i j : ℝ) := by
  simp only [total2,total_cast]

def Side.basis (s : Side) (n : ℕ) : Ends.Basis (Fin n) where
  initial := .of fun i _ => (s.seed i:ℝ)
  trans z := .of fun i j => (s.trans z i j:ℝ) / s.unit
  read := .of fun _ i => if i.val = s.vacuum then 1 else 0
  tag i := if s.odd i then -1 else 1

def Side.matrix (s : Side) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (s.gram i j:ℝ) / s.scale

def Side.weighted (s : Side) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (s.weight i j:ℝ) / 2^80

def Side.P (s : Side) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun i => (s.diag i:ℝ)

def Side.cost (s : Side) (n : ℕ) :=
  pull ((s.basis n).trans false) (s.P n) + pull ((s.basis n).trans true) (s.P n)

theorem Side.cost_transpose (s : Side) (n : ℕ) : (s.cost n)ᵀ = s.cost n := by
  simp only [Side.cost,pull,Side.P,transpose_add,transpose_mul,transpose_transpose,
    diagonal_transpose,Matrix.mul_assoc]

theorem Side.cost_entry (s : Side) (i j : Fin n) :
    s.cost n i j = (stein n s i j : ℝ) / (s.unit:ℝ)^2 := by
  simp only [cost,pull,Matrix.add_apply,Matrix.mul_apply,transpose_apply,P,
    diagonal_apply,basis,of_apply,mul_ite,stein,total_cast,Int.cast_mul,
    Int.cast_add,Int.cast_natCast,Finset.sum_div,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp
  ring

structure Pass (n : ℕ) (s : Side) : Prop where
  unit : 0 < s.unit
  scale : 0 < s.scale
  stores : ∀ i : Fin n, storage n s i = true
  equates : ∀ i j : Fin n, equation n s i j = true

theorem passed (h : testSide n s = true) : Pass n s := by
  simp only [testSide,Bool.and_eq_true,decide_eq_true_eq,every_eq] at h
  exact ⟨h.1.1,h.1.2,fun i => (h.2 i i.isLt).1,fun i j => (h.2 i i.isLt).2 j j.isLt⟩

theorem Pass.facts (h : Pass n s) (i : Fin n) :
    (0 < s.axis i ∧ 0 < s.diag i) ∧
      (1001:ℤ)^2 * total (fun j => |stein n s i j| * s.axis j) n ≤
        1000^2 * (s.unit:ℤ)^2 * ((s.diag i:ℤ)-1) * s.axis i := by
  simpa only [storage,Bool.and_eq_true,decide_eq_true_eq] using h.stores i

theorem Pass.sym (h : Pass n s) : (s.matrix n)ᵀ = s.matrix n := by
  ext i j
  have a := h.equates j i
  simp only [equation,Bool.and_eq_true,decide_eq_true_eq] at a
  simp only [Side.matrix,transpose_apply,of_apply,a.1]

end
end Theory.KitaevCut.Inset.Machine.Shell
