import SurvivalLimit

/-!
# Averaging two configurations at an empty site
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Reset
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

abbrev Vec (n : ℕ) := Config n → ℝ

def size (n : ℕ) := ((n+3:ℕ):ℝ)
theorem size_pos (n : ℕ) : 0 < size n := by unfold size; positivity

def flat (n : ℕ) : Vec n := fun _ => 1

def part (j : Fin (n+3)) (u : Vec n) : Vec n := fun x =>
  if x.1 j = 0 then 0 else (u x + u (turn j x)) / 2

def extra (n : ℕ) : Table n := kernel 1 n - (2:ℝ) • kernel 0 n

theorem extra_row (u : Vec n) (x : Config n) :
    (extra n *ᵥ u) x = ∑ j : Fin (n+3), 2*part j u x := by
  rw [extra,sub_mulVec,smul_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    kernel_row,kernel_row,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [idle,jump,part]
  split <;> ring

theorem split_walk (s : ℝ) (u : Vec n) :
    kernel s n *ᵥ u = (1+s) • (kernel 0 n *ᵥ u) + s • (extra n *ᵥ u) := by
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,extra_row,kernel_row,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [idle,jump,part]
  split <;> ring

theorem flat_walk (n : ℕ) : kernel 0 n *ᵥ flat n = size n • flat n := by
  funext x
  rw [kernel_row,Pi.smul_apply,smul_eq_mul]
  have eq (j : Fin (n+3)) :
      idle 0 (x.1 j) * flat n x + jump 0 (x.1 j) * flat n (turn j x) = 1 := by
    unfold idle jump flat
    split <;> norm_num
  simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

theorem extra_symm (n : ℕ) : (extra n)ᵀ = extra n := by
  rw [extra,transpose_sub,transpose_smul,kernel_symm,kernel_symm]

theorem dot_pos {u v : Vec n} (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 < v x) : 0 < u ⬝ᵥ v :=
  Finset.sum_pos (fun x _ => mul_pos (hu x) (hv x)) Finset.univ_nonempty

theorem dot_symm {A : Table n} (hA : Aᵀ = A) (u v : Vec n) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec,← mulVec_transpose,hA,dotProduct_comm]

end
end Theory.KitaevPauli.Ring.Reset
