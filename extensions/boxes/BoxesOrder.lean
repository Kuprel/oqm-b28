import BoxesWindow

/-!
# Comparisons on the whole triangle imply monotone density
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Boxes
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open PathGap Real

theorem mass_order (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (hab : α < β) (h : Local n k k) :
    mass α n k ≤ mass β n k := by
  have ht := parameter_pos hb
  have hs := strict_parameter ha hab
  obtain ⟨u,hu,v,hv,hf⟩ := diagonal ht hs n k
  have hp := ht.trans hu.1
  have hc := nonpositive h hp.le hv.1.le
  rw [mixed_eq hp.le hv.1.le] at hc
  have hm : mixed n k u v ≤ 0 := nonpos_of_mul_nonpos_right hc (mul_pos hp hv.1)
  have hl := hf.trans (mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (pow_le_pow_left₀ ht.le hs.le _)) hm)
  rw [score_mass ha,score_mass hb] at hl
  exact (Real.log_le_log_iff (mass_pos' ha _ _) (mass_pos' hb _ _)).mp (by linarith only [hl])

theorem density_order (h : ∀ m : ℕ, ∃ n ≥ m, Local n (steps n) (steps n)) :
    AntitoneOn densityE (Ioo (0:ℝ) (1/2)) := by
  intro α ha β hb hab
  rcases hab.eq_or_lt with rfl|hlt
  · exact le_rfl
  apply Along.density _ ha hb
  intro m
  obtain ⟨n,hn,ht⟩ := h m
  exact ⟨n,hn,mass_order ha hb hlt ht⟩

end
end Theory.KitaevPauli.Ring.Boxes
