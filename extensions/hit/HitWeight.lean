import HitShift

/-!
# The probability weights are consecutive differences of free masses
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Hit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}

def weight (α : ℝ) (n k : ℕ) : Vec n :=
  (Survival.factor (parameter α) n ^ k)⁻¹ • fromOne (parameter α) n k

def pinned (α : ℝ) (n k : ℕ) := weight α n k (point 0)
def volume (α : ℝ) (n k : ℕ) := mass α n k / 2^(n+2)

theorem weight_empty (α : ℝ) (n : ℕ) : weight α n 0 = singles n := by
  simp [weight,fromOne]

theorem weight_next (α : ℝ) (n k : ℕ) : weight α n (k+1) = step α (weight α n k) := by
  rw [weight,weight,step,fromOne,fromOne,pow_succ,pow_succ' (kernel _ n),_root_.mul_inv_rev,
    mulVec_smul,smul_smul,mulVec_mulVec]

theorem weight_nn (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) : 0 ≤ weight α n k := by
  induction k with
  | zero => rw [weight_empty]; exact singles_nonneg n
  | succ k ih => rw [weight_next];exact step_pos ha ih

theorem weight_inv (α : ℝ) (n k : ℕ) : Invariant (weight α n k) := by
  induction k with
  | zero => rw [weight_empty]; exact invariant_singles n
  | succ k ih => rw [weight_next]; exact ih.step α

theorem weight_sum (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    back (parameter α) n k = Survival.factor (parameter α) n ^ k * ((n+3:ℕ):ℝ) * pinned α n k := by
  have hp := pow_pos (factor_pos (parameter_pos ha).le n) k
  have he : ((n+3:ℕ):ℝ) * pinned α n k = ∑ i : Fin (n+3), weight α n k (point i) := by
    simp only [(weight_inv α n k).common,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,pinned]
  rw [mul_assoc,he]
  simp only [back,weight,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,mul_inv_cancel_left₀ hp.ne']

theorem volume_empty (α : ℝ) (n : ℕ) : volume α n 0 = 1 := by
  rw [volume,mass,paths,pow_zero,pow_zero,div_one]
  simp [total,Matrix.one_apply,states]

theorem volume_drop (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    volume α n (k+1) + (1-2*α)^2 * pinned α n k = volume α n k := by
  have hl := balance_param (Ioo_subset_Ioc_self ha) n k
  rw [weight_sum ha] at hl
  have hα := ha.1
  have hs : (parameter α)^2 * ((n+3:ℕ):ℝ) =
      Survival.factor (parameter α) n * (1-2*α)^2 := by
    unfold Survival.factor parameter
    field_simp
    ring
  have hp := factor_pos (parameter_pos ha).le n
  rw [volume,volume,mass,mass,pow_succ]
  field_simp
  linear_combination -hl - 2^(n+2)*Survival.factor (parameter α) n ^ k*pinned α n k*hs

end
end Theory.KitaevPauli.Ring.Hit
