import BoxRiseWitness

/-!
# Sparse exceptional rows suffice for a single transition
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.BoxRise
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo Filter Boxes PathGap
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Real

theorem failures (ha : α ∈ Icc (23/50:ℝ) (1/2)) (hz : densityE α = 0)
    (hb : β ∈ Icc α (1/2:ℝ)) (n : ℕ) (ht : 26 ≤ ((n+3:ℕ):ℝ)*densityE β) :
    ((n+3:ℕ):ℝ)^2*densityE β < (failed n:ℝ)*log (2*(trials n:ℝ)) := by
  have hp : (1:ℝ) ≤ 2*(trials n:ℝ) := by exact_mod_cast length_pos n
  exact (many ha hz hb n ht).trans_le (mul_le_mul_of_nonneg_right
    (by exact_mod_cast distinct n) (log_nonneg hp))

def Sparse (b : ℕ → ℕ) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ m : ℕ, ∃ n ≥ m,
    (b n:ℝ)*log (2*(trials n:ℝ)) ≤ ((n+3:ℕ):ℝ)^2*d

theorem zero_of_sparse (ha : α ∈ Icc (23/50:ℝ) (1/2)) (hz : densityE α = 0)
    (hb : β ∈ Icc α (1/2:ℝ)) (h : Sparse fun n => count n (width n)) : densityE β = 0 := by
  apply le_antisymm _ (density_nonneg ⟨by linarith [ha.1,hb.1],hb.2⟩)
  by_contra! hp
  obtain ⟨m,hm⟩ := exists_nat_gt (26/densityE β)
  obtain ⟨n,hn,ht⟩ := h _ hp m
  have he : (m:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (show m ≤ n+3 by omega)
  exact (many ha hz hb n ((div_lt_iff₀ hp).mp (hm.trans_le he)).le).not_ge ht

theorem single_of_sparse (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p)
    (hl : 23/50 ≤ p) (h : Sparse failed) :
    ∀ a ∈ Icc p (1/2:ℝ), densityE a = 0 := by
  intro a ha
  apply zero_of_sparse ⟨hl,hp.1.1.2⟩ hp.1.2 ha
  intro d hd m
  obtain ⟨n,hn,ht⟩ := h d hd m
  have he : (1:ℝ) ≤ 2*(trials n:ℝ) := by exact_mod_cast length_pos n
  exact ⟨n,hn,(mul_le_mul_of_nonneg_right (by exact_mod_cast distinct n)
    (log_nonneg he)).trans ht⟩

end
end Theory.KitaevPauli.Ring.BoxRise
