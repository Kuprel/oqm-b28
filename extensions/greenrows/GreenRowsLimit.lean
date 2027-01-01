import GreenRowsCompare

/-!
# A sufficient condition using labels and rows
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenRows
open Survival UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

def Unbounded : Prop := ∀ m : ℕ, ∃ n ≥ m, Valid n

theorem Unbounded.density (h : Unbounded) (ha : 0 < α) (hab : α < β) (hb : β < 1/2) :
    α^2 * densityE β ≤ β^2 * densityE α := by
  by_contra! he
  have a := (ring_limit (show α ∈ Icc (0:ℝ) (1/2) from
    ⟨ha.le,(hab.trans hb).le⟩)).const_mul (β^2)
  have b := (ring_limit (show β ∈ Icc (0:ℝ) (1/2) from
    ⟨(ha.trans hab).le,hb.le⟩)).const_mul (α^2)
  obtain ⟨l,hl,hr⟩ := exists_between he
  obtain ⟨m,hm⟩ := eventually_atTop.1 (((tendsto_order.1 a).2 l hl).and
    ((tendsto_order.1 b).1 l hr))
  obtain ⟨n,hn,hv⟩ := h m
  have f := (hm n hn).1.trans (hm n hn).2
  rw [← mul_div_assoc,← mul_div_assoc] at f
  exact f.not_ge (div_le_div_of_nonneg_right (hv.ring ha hab hb) (by positivity))

theorem Unbounded.single (h : Unbounded) (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (h0 : 0 < p) :
    ∀ β ∈ Icc p (1/2 : ℝ), densityE β = 0 := by
  intro β hb
  rcases hb.1.eq_or_lt with rfl|hβ
  · exact hp.1.2
  rcases hb.2.eq_or_lt with rfl|hb'
  · exact density_half
  have g := h.density h0 hβ hb'
  rw [show densityE p = 0 from hp.1.2,mul_zero] at g
  exact le_antisymm (nonpos_of_mul_nonpos_right g (by positivity))
    (density_nonneg ⟨(h0.trans hβ).le,hb'.le⟩)

end
end Theory.KitaevPauli.Ring.GreenRows
