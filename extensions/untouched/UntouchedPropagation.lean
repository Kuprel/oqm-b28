import UntouchedStep

/-! Each time step adds at most one site to the spin product. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Untouched
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

def Triple (s : Mask n) (v : Site n) (f g h : Config n → ℝ) :=
  readout s (plain v f) + readout s (along v g) + readout s (against v h)

theorem same (s : Mask n) (v : Site n) (f g h : Config n → ℝ)
    (he : ∀ u, phase s (turn v u) = phase s u) :
    Triple s v f g h = readout s f +
      (readout s g + readout (swapBit s (v+1)) g) + readout s h := by
  unfold Triple
  rw [straight,forward,backward]
  simp only [he,ite_self]
  suffices e : (∑ u : Config n,
      (if u.1 (v+1) = 0 then 0 else phase s u+phase s u)*g u) =
      readout s g + readout (swapBit s (v+1)) g by rw [e];rfl
  rw [readout,readout,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [phase_swap,z]
  split <;> ring

theorem opposite (s : Mask n) (v : Site n) (f g h : Config n → ℝ)
    (he : ∀ u, phase s (turn v u) = -phase s u) :
    Triple s v f g h =
      readout (swapBit s v) f + readout (swapBit s (v+1)) h := by
  have ha (i : Site n) (u : Config n) :
      (if u.1 i = 0 then -phase s u else phase s u) = phase (swapBit s i) u := by
    rw [phase_swap,z]
    split <;> ring
  unfold Triple
  rw [straight,forward,backward]
  simp only [he,ha,add_neg_cancel,ite_self,zero_mul,Finset.sum_const_zero,add_zero]
  rfl

theorem nonneg_step (s : Mask n) (v : Site n) (f g h : Config n → ℝ)
    (hf : ∀ t : Mask n, t.card ≤ s.card+1 → 0 ≤ readout t f)
    (hg : ∀ t : Mask n, t.card ≤ s.card+1 → 0 ≤ readout t g)
    (hh : ∀ t : Mask n, t.card ≤ s.card+1 → 0 ≤ readout t h) :
    0 ≤ Triple s v f g h := by
  rcases phase_turn s v with e|e
  · rw [same s v f g h e]
    exact add_nonneg (add_nonneg (hf s (by omega))
      (add_nonneg (hg s (by omega)) (hg _ (swap_size _ _)))) (hh s (by omega))
  · rw [opposite s v f g h e]
    exact add_nonneg (hf _ (swap_size _ _)) (hh _ (swap_size _ _))

end
end Theory.KitaevPauli.Ring.Untouched
