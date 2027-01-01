import GreenRowsSeries

/-!
# The physical quadratic matrix on the odd configurations
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenRows
open Survival UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

def count (n : ℕ) : ℝ := ((n+3:ℕ):ℝ)

theorem count_pos (n : ℕ) : 0 < count n := by unfold count; positivity

def arg (n : ℕ) (α : ℝ) : ℝ := count n * parameter α

def op (n : ℕ) (t : ℝ) : Survival.Table n :=
  count n • (factor t n • (1 : Survival.Table n) - kernel t n)

def level (n : ℕ) (α : ℝ) : ℝ := count n * ringE α n / (2*α^2)

theorem op_symm (n : ℕ) (t : ℝ) : (op n t)ᵀ = op n t := by
  rw [op,transpose_smul,transpose_sub,transpose_smul,transpose_one,kernel_symm]

theorem factor_level (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    count n * (factor (parameter α) n - factor (parameter α) n * root α n) =
    level n α := by
  have h := ha.1
  rw [level]
  unfold factor root parameter count
  field_simp
  ring

theorem eigen_op (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    ∃ u : Config n → ℝ, (∀ x, 0 < u x) ∧ op n (parameter α) *ᵥ u = level n α • u := by
  obtain ⟨u,hu,he⟩ := eigen ha n
  refine ⟨u,hu,?_⟩
  rw [op,smul_mulVec,sub_mulVec,smul_mulVec,one_mulVec,he,← sub_smul,smul_smul,
    factor_level ha]

def occ (i : Fin 2) : ℝ := if i = 0 then 1 else 0

theorem per_site (x y s q : ℝ) (b : Fin 2) :
    q * ((1+s)^2*x - (idle s b * x + jump s b * y)) =
      q * occ b * (x-y) + q*s * (2*occ b*x-y) + q*s^2*x := by
  unfold occ idle jump
  split <;> ring

theorem op_row (v : Config n → ℝ) (x : Config n) (s : ℝ) :
    (op n s *ᵥ v) x =
     (∑ j, count n * occ (x.1 j) * (v x - v (turn j x))) +
     (count n*s) * (∑ j, (2*occ (x.1 j)*v x - v (turn j x))) +
     (count n*s)^2 * v x := by
  rw [op,smul_mulVec,sub_mulVec,smul_mulVec,one_mulVec,Pi.smul_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul,kernel_row]
  have e : factor s n * v x = ∑ _j : Fin (n+3), (1+s)^2*v x := by
    rw [factor,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
  rw [e,← Finset.sum_sub_distrib,Finset.mul_sum]
  simp only [per_site,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,count]
  ring

end
end Theory.KitaevPauli.Ring.GreenRows
