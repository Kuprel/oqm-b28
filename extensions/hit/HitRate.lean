import HitLaw

/-!
# The best geometric upper bound on all excursion weights
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Hit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}

def Rates (α : ℝ) (n : ℕ) := {y : ℝ | 0 ≤ y ∧ ∀ j : ℕ, law α n j ≤ y^j}

def rate (α : ℝ) (n : ℕ) := sInf (Rates α n)

theorem rates_closed (α : ℝ) (n : ℕ) : IsClosed (Rates α n) := by
  have he : Rates α n = Ici 0 ∩ ⋂ j : ℕ, {x : ℝ | law α n j ≤ x^j} := by
    ext x
    simp [Rates]
  rw [he]
  exact isClosed_Ici.inter (isClosed_iInter fun j =>
    isClosed_le continuous_const (continuous_id.pow j))

theorem root_mem (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) : root α n ∈ Rates α n :=
  ⟨root_nonneg ha n,law_decay ha n⟩

theorem rate_le (h : y ∈ Rates α n) : rate α n ≤ y :=
  csInf_le ⟨0,fun _ hz => hz.1⟩ h

theorem rate_mem (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) : rate α n ∈ Rates α n :=
  (rates_closed α n).csInf_mem ⟨root α n,root_mem ha n⟩ ⟨0,fun _ hz => hz.1⟩

theorem rate_order (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    0 ≤ rate α n ∧ rate α n ≤ root α n ∧ root α n < 1 :=
  ⟨(rate_mem ha n).1,rate_le (root_mem ha n),root_strict ha n⟩

theorem law_geometric (ha : α ∈ Ioo (0:ℝ) (1/2)) (hy : y ∈ Rates α n)
    (hb : 0 ≤ b) (h : b*y < 1) (k : ℕ) :
    (∑ j ∈ Finset.range k, b^j * term α n (j+1)) ≤
      (2*α)^2 / ((n+3:ℕ):ℝ) / (1-b*y) := by
  have hy' := hy.1
  calc
    _ ≤ ∑ j ∈ Finset.range k, (2*α)^2 / ((n+3:ℕ):ℝ) * (b*y)^j := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [term_law ha,mul_pow b y,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hy.2 j)
        (pow_nonneg hb _)) (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum,geom_sum_eq h.ne,← neg_sub (1:ℝ) (b*y),div_neg,
        le_div_iff₀ (sub_pos.mpr h)]
      have hl := mul_nonneg (by positivity : 0 ≤ (2*α)^2/((n+3:ℕ):ℝ))
        (pow_nonneg (mul_nonneg hb hy') k)
      rw [mul_assoc,neg_mul,div_mul_cancel₀ _ (sub_pos.mpr h).ne']
      linarith only [hl]

theorem f_geometric (ha : α ∈ Ioo (0:ℝ) (1/2)) (hy : y ∈ Rates α n)
    (hb : 0 ≤ b) (h : b*y < 1) (k : ℕ) :
    f α b n (k+1) ≤ b * f α 1 n 1 + b^2 * ((2*α)^2/((n+3:ℕ):ℝ)/(1-b*y)) := by
  rw [first_long α b n k,f_one,one_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (law_geometric ha hy hb h k) (sq_nonneg _)) _

end
end Theory.KitaevPauli.Ring.Hit
