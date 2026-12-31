import CascadeLevel

/-!
# Choosing a positive interval ending in a zero
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cascade
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {u v : Vec n} {x y w d g M : ℝ}

def Stretch (y r : ℝ) : Prop := rootLimit < y ∧ y < r ∧ r ≤ lastLimit ∧ bulk r = 0 ∧
  ∀ x ∈ Ico y r, 0 < Descent.limit x

theorem stretch (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) : ∃ y r, Stretch y r := by
  obtain ⟨y,hy,hy'⟩ := Descent.positive_interior hp fail
  have hy₀ := rootLimit_mem.1.trans_lt hy.1
  have hc : Continuous (fun t : ℝ => bulk (max y t)) :=
    bulk_continuous.comp_continuous (continuous_const.max continuous_id)
      (fun _ => hy₀.le.trans (le_max_left _ _))
  have hi := (isCompact_Icc (a := y) (b := lastLimit)).inter_right
    (isClosed_eq hc (continuous_const (y := (0:ℝ))))
  obtain ⟨r,hr,hmin⟩ := hi.exists_isLeast
    ⟨lastLimit,⟨hy.2.le,le_rfl⟩,by simpa [max_eq_right hy.2.le] using lastLimit_zero⟩
  have hb : bulk r = 0 := by
    have he : bulk (max y r) = 0 := hr.2
    rwa [max_eq_right hr.1.1] at he
  have hyr : y < r := by
    refine lt_of_le_of_ne hr.1.1 ?_
    intro h
    exact hy'.ne' ((Descent.limit_zero_iff hy₀).mpr (h.symm ▸ hb))
  refine ⟨y,r,hy.1,hyr,hr.1.2,hb,fun x hx => ?_⟩
  refine lt_of_le_of_ne (sq_nonneg _) (Ne.symm ?_)
  intro h
  have hz := (Descent.limit_zero_iff (hy₀.trans_le hx.1)).mp h
  apply hx.2.not_ge
  apply hmin
  exact ⟨⟨hx.1,hx.2.le.trans hr.1.2⟩,by simpa [max_eq_right hx.1] using hz⟩

theorem rate_scale (hy : 0 < y) (hx : y ≤ x) (hd : 0 ≤ d) (hg : 1 ≤ g)
    (hm : d ≤ M*g) : rate x d ≤ rate y M * g := by
  have h1 : (d+1)/x ≤ (M+1)*g/y := by
    have hh : d+1 ≤ (M+1)*g := by linarith
    exact (div_le_div_of_nonneg_left (by positivity) hy hx).trans
      (div_le_div_of_nonneg_right hh hy.le)
  have h2 : rate x d = 1 + 8*((d+1)/x) := by rw [rate]; ring
  have h3 : rate y M * g = g + 8*((M+1)*g/y) := by rw [rate]; ring
  rw [h2,h3]
  linarith only [h1,hg]

theorem window (hs : Stretch y r) (hm : 0 ≤ M) (hw : w < r) :
    ∃ x, w < x ∧ y < x ∧ x < r ∧ 0 < Descent.limit x ∧
      ∀ d g : ℝ, 0 ≤ d → 1 ≤ g → d ≤ M*g → rate x d * (r-x) ≤ g/2 := by
  obtain ⟨hy,hyr,_,_,hh⟩ := hs
  have hp := rootLimit_mem.1.trans_lt hy
  have hz : 0 < rate y M := by unfold rate; positivity
  obtain ⟨x,hx,hxr⟩ := exists_between (max_lt (max_lt hw hyr)
    (sub_lt_self r (show 0 < 1/(2*rate y M) by positivity)))
  obtain ⟨hu,hv⟩ := max_lt_iff.mp hx
  obtain ⟨hw',hy'⟩ := max_lt_iff.mp hu
  refine ⟨x,hw',hy',hxr,hh x ⟨hy'.le,hxr⟩,fun d g hd hg hmg => ?_⟩
  have he := (lt_div_iff₀ (show 0 < 2*rate y M by positivity)).mp
    (show r-x < 1/(2*rate y M) by linarith)
  linarith only [mul_le_mul_of_nonneg_right (rate_scale hp hy'.le hd hg hmg)
    (sub_nonneg.mpr hxr.le),mul_le_mul_of_nonneg_right he.le
    ((show (0:ℝ) ≤ 1 by norm_num).trans hg)]

end
end Theory.KitaevCut.Cascade
