import ResetClear

/-!
# Sufficiency of a comparison on unscaled walk powers
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Reset
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

def reach (s : ℝ) (n k : ℕ) : Vec n := (1 + kernel s n)^k *ᵥ flat n

def speed (α : ℝ) (n : ℕ) := factor (parameter α) n * root α n

theorem reach_limit (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    ∃ u : Vec n, Mode α u ∧ Tendsto
      (fun k : ℕ => ((1+speed α n)⁻¹ ^ (2*k)) • reach (parameter α) n (2*k))
      atTop (𝓝 u) := by
  obtain ⟨u,hu,he⟩ := mode_exists ha n
  have hx := (parameter_pos ha).le
  have hc : 0 ≤ speed α n := mul_nonneg (factor_pos hx n).le (root_nonneg ha n)
  simpa only [Mode,stay,smul_pow,smul_mulVec,speed,reach] using
    (stay_limit hu (kernel_nonneg hx n) (kernel_symm _ _) he hc)

theorem modes_of_reach (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (h : ∃ᶠ k in atTop, Compare (reach (parameter α) n (2*k))
      (reach (parameter β) n (2*k))) :
    ∃ u v : Vec n, Mode α u ∧ Mode β v ∧ pair u v ≤ mean u * mean v := by
  obtain ⟨u,hu,hf⟩ := reach_limit ha n
  obtain ⟨v,hv,hg⟩ := reach_limit hb n
  exact ⟨u,v,hu,hv,(pair_le_iff hu.1 hv.1).mpr
    (compare_limit hf hg (h.mono fun _ hk => compare_smul hk _ _))⟩

theorem single_of_reach
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p)
    (hpos : 0 < p)
    (test : ∀ s t : ℝ, 0 < t → t < s →
      ∃ᶠ n in atTop, ∃ᶠ k in atTop, Compare (reach s n (2*k)) (reach t n (2*k))) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_modes hp hpos
  intro α β hα hab hβ
  have ha : α ∈ Ioo (0:ℝ) (1/2) := ⟨hα,hab.trans hβ⟩
  have hb : β ∈ Ioo (0:ℝ) (1/2) := ⟨hα.trans hab,hβ⟩
  exact (test _ _ (parameter_pos hb) (strict_param ha.1 hab)).mono fun _ => modes_of_reach ha hb

end
end Theory.KitaevPauli.Ring.Reset
