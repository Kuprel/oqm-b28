import ConeSquareForm
import ConeSquareExample

/-!
# From the retained squares to a comparison for the density
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.ConeSquare
open InverseCone ConeWeights KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} {r v : ι → ℝ}
variable {n m k : ℕ} {b t α β p : ℝ}

def Certificate (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (label : Bits (n+3) → ι) (A : Matrix ι ι ℝ)
    (C : ℕ → Matrix ι ι ℝ) (d : ℕ → ℝ) (m : ℕ),
    Covers label ∧ Represents label A ∧ Recurs A C d m ∧
      ∀ j < m, Fits (mass label) (C j)

theorem Certificate.ring (h : Certificate n) (ha : 0 < α) (hab : α < β) (hb : β < 1/2) :
    α^2 * ringE β n ≤ β^2 * ringE α n := by
  obtain ⟨ι,fi,de,label,A,C,d,m,hL,hA,hC,hD⟩ := h
  have wa : α ∈ Ioo (0:ℝ) (1/2) := ⟨ha,hab.trans hb⟩
  have wb : β ∈ Ioo (0:ℝ) (1/2) := ⟨ha.trans hab,hb⟩
  obtain ⟨v,hv,hp,he⟩ := lifted_ground hL wa
  have hx := form_fit hA hC hD wb hv
  have hy := defect_lower ha.le
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab.le) hx))
  have hz := energy_pos (by omega) wb (ring_ground β n)
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_left hy hz.le,defect_bound wb he]

def Cofinal : Prop := ∀ m : ℕ, ∃ n ≥ m, Certificate n

theorem Cofinal.density (h : Cofinal) (ha : 0 < α) (hab : α < β) (hb : β < 1/2) :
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

theorem Cofinal.single (h : Cofinal) (hp : FirstZero p) (h0 : 0 < p) :
    SingleZeroSet p := by
  intro β hb
  rcases hb.1.eq_or_lt with rfl|hβ
  · exact hp.1.2
  rcases hb.2.eq_or_lt with rfl|hb'
  · exact density_half
  have g := h.density h0 hβ hb'
  rw [show densityE p = 0 from hp.1.2,mul_zero] at g
  exact le_antisymm (nonpos_of_mul_nonpos_right g (by positivity))
    (density_nonneg ⟨(h0.trans hβ).le,hb'.le⟩)

variable [DecidableEq ι]
variable {C : ℕ → Matrix ι ι ℝ} {d : ℕ → ℝ} {label : Bits (n+3) → ι}

theorem of_tables (hL : Covers label)
    (hA : ∀ x, negative x → ∀ k, A (label x) k = entry label x k)
    (hr : Recurs A C d m) (hc : ∀ j < m, Fits (mass label) (C j)) :
    Certificate n :=
  ⟨ι,inferInstance,inferInstance,label,A,C,d,m,hL,represents_of_rows hA,hr,hc⟩

end
end Theory.KitaevPauli.Ring.ConeSquare
