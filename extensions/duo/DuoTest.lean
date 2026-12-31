import DuoEnergy

/-!
# A sufficient condition using the covariance at unequal weights
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Duo
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

/-- An upper bound for the covariance divided by the product of the weights. -/
def Budget (α β : ℝ) (n : ℕ) (d : ℝ) : Prop :=
  ∀ x ∈ Ioo (parameter β) (parameter α), ∀ y ∈ Ioo (0:ℝ) (parameter α),
    covariance n ((n+3)^2) x y ≤ d*x*y

theorem finite_bound (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (hab : α < β) (hz : densityE α = 0) (h : Budget α β n d) :
    2*((n+3:ℕ):ℝ)*(((n+3:ℕ):ℝ)*densityE β - 1) <
      (parameter α^2-parameter β^2)*d := by
  obtain ⟨u,hu,v,hv,he⟩ := finite_covariance ha hb hab hz n
  have hp := (parameter_pos hb).trans hu.1
  have hs : 0 ≤ parameter α ^ 2 - parameter β ^ 2 := sub_nonneg.mpr
    (pow_le_pow_left₀ (parameter_pos hb).le (strict_parameter ha hab).le _)
  have ht := he.trans_le (mul_le_mul_of_nonneg_left (h u hu v hv) hs)
  rw [← mul_assoc _ (d*u),← mul_assoc _ d] at ht
  exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right ht hv.1.le) hp.le

theorem zero_of_budget (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (hab : α < β) (hz : densityE α = 0)
    (h : ∀ d : ℝ, 0 < d → ∀ m : ℕ, ∃ n ≥ m, Budget α β n (d * (((n+3)^2:ℕ):ℝ))) :
    densityE β = 0 := by
  rcases (density_nonneg (Ioo_subset_Icc_self hb)).eq_or_lt with he|he
  · exact he.symm
  obtain ⟨m,hm⟩ := positive_covariance ha hb hab hz he
  have hs : 0 < parameter α ^ 2 - parameter β ^ 2 := sub_pos.mpr
    (pow_lt_pow_left₀ (strict_parameter ha hab) (parameter_pos hb).le (by decide))
  obtain ⟨n,hn,ht⟩ := h _ (div_pos he hs) m
  obtain ⟨u,hu,v,hv,hf⟩ := hm n hn
  have hr := hf.trans_le (mul_le_mul_of_nonneg_left (ht u hu v hv) hs.le)
  rw [← mul_assoc _ (_*_*_),← mul_assoc _ (_*_),← mul_assoc,
    mul_div_cancel₀ _ hs.ne'] at hr
  exact (lt_irrefl _ hr).elim

theorem single_of_budget (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p)
    (hl : 0 < p)
    (h : ∀ β ∈ Ioo p (1/2:ℝ), ∀ d : ℝ, 0 < d → ∀ m : ℕ,
      ∃ n ≥ m, Budget p β n (d * (((n+3)^2:ℕ):ℝ))) :
    ∀ a ∈ Icc p (1/2:ℝ), densityE a = 0 := by
  intro a ha
  rcases ha.1.eq_or_lt with rfl|h1
  · exact hp.1.2
  rcases ha.2.eq_or_lt with rfl|h2
  · exact density_half
  exact zero_of_budget ⟨hl,h1.trans h2⟩ ⟨hl.trans h1,h2⟩ h1 hp.1.2 (h _ ⟨h1,h2⟩)

end
end Theory.KitaevPauli.Ring.Duo
