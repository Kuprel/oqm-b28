import SurvivalWalk

/-!
# The positive eigenvector of the walk

Changing variables brings the periodic ground-state equation to an
equation with nonnegative entries and a common scalar denominator.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Theory.KitaevPauli.Ring.Survival
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k : ℕ} {a b r s t c d p K x y α β : ℝ}

def parameter (α : ℝ) := (1-2*α)/(2*α)

theorem parameter_pos (ha : α ∈ Ioo (0:ℝ) (1/2)) : 0 < parameter α :=
  div_pos (by linarith [ha.2]) (by have := ha.1; positivity)

theorem parameter_order (ha : α ∈ Ioo (0:ℝ) (1/2)) (hab : α < β) :
    parameter β ≤ parameter α := by
  have hp := ha.1
  have hq := hp.trans hab
  rw [parameter,parameter,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

def rateAt (α : ℝ) (b : Fin 2) := α*(1-α+α*z b)
def diagonalAt (α : ℝ) (b : Fin 2) := ((1-α)^2+α^2)/2 + α*(1-α)*z b

theorem positive_state (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    ∃ u : Config n → ℝ, (∀ x, 0 < u x) ∧ ∀ x : Config n,
      ((∑ j, diagonalAt α (x.1 j)) - ringE α n) * u x =
        ∑ j, rateAt α (x.1 j) * u (turn j x) := by
  obtain ⟨v,hv,hx⟩ := exists_at (by omega) ha (ring_ground α n) (ref_neg n)
  let r := ringRule (Ioo_subset_Ioc_self ha) (show 2 < n+3 by omega) (ringE α n)
  let w := SignRule.modulus negative gauge v
  have hw := r.modulus_kernel (ring_ground α n).1 (mem_iff.mp hv)
  have eq (x : Bits (n+3)) (h : negative x) : (gauge x : ℂ) * w x = ↑‖v x‖ := by
    rw [show w x = ↑(gauge x * ‖v x‖) from ite_eq_left h,
      ← Complex.ofReal_mul,← mul_assoc,gauge_sq,one_mul]
  refine ⟨fun x => ‖v x.1‖,fun x => norm_pos_iff.mpr (fun he =>
    hx (zeros (Ioo_subset_Ioc_self ha) (by omega) (ring_ground α n).1
      (mem_iff.mp hv) x.2 he (ref_neg n))),fun x => ?_⟩
  have hr := r.row x.2 w
  rw [hw, Pi.zero_apply, mul_zero,eq _ x.2] at hr
  have e := sub_eq_zero.mp hr.symm
  rw [← Complex.ofReal_mul] at e
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  refine e.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [eq _ (r.closed x.2 j),← Complex.ofReal_mul]
  rfl

theorem idle_scale (ha : 0 < α) (v : Fin 2) :
    2 * α^2 * idle (parameter α) v = 1/2 - diagonalAt α v := by
  unfold idle parameter diagonalAt z
  split <;> field_simp <;> ring

theorem jump_scale (ha : 0 < α) (v : Fin 2) :
    2 * α^2 * jump (parameter α) v = rateAt α v := by
  unfold jump parameter rateAt z
  split <;> field_simp <;> ring

def factor (s : ℝ) (n : ℕ) : ℝ := ((n+3:ℕ):ℝ) * (1+s)^2

def root (α : ℝ) (n : ℕ) := 1 - 2*ringE α n / ((n+3:ℕ):ℝ)

theorem factor_pos (hs : 0 ≤ s) (n : ℕ) : 0 < factor s n := by
  unfold factor
  positivity

theorem factor_root (ha : 0 < α) (n : ℕ) :
    2*α^2 * (factor (parameter α) n * root α n) = ((n+3:ℕ):ℝ)/2 - ringE α n := by
  unfold factor parameter root
  field_simp
  ring

theorem eigen (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    ∃ u : Config n → ℝ, (∀ x, 0 < u x) ∧
      kernel (parameter α) n *ᵥ u = (factor (parameter α) n * root α n) • u := by
  obtain ⟨u,hu,he⟩ := positive_state ha n
  refine ⟨u,hu,?_⟩
  funext x
  have hp := ha.1
  apply mul_left_cancel₀ (show 2 * α^2 ≠ 0 by positivity)
  rw [kernel_row,Pi.smul_apply,smul_eq_mul,← mul_assoc _ (factor _ _ * _),factor_root hp]
  simp only [Finset.mul_sum,mul_add,← mul_assoc,idle_scale hp,jump_scale hp,
    Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib]
  rw [← he x,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end
end Theory.KitaevPauli.Ring.Survival
