import CrownMix
import Kitaev.Modulus

/-! Height and area of a possible return of positive energy density. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Trial.Crown
open KitaevLimit Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

variable {a b l m r x h h' u v w : ℝ}

private theorem integrable (hl : 0 ≤ l) (hr : r ≤ 1/2) (ord : l ≤ r) :
    IntervalIntegrable densityE volume l r := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ord]
  exact density_continuous.mono (Icc_subset_Icc hl hr)

structure Tile (l r h u : ℝ) : Prop where
  left : 0 ≤ l
  right : r ≤ 1/2
  order : l ≤ r
  height : ∀ x ∈ Icc l r, densityE x ≤ h
  area : (∫ y in l..r, densityE y) ≤ u

theorem Tile.join (s : Tile l m h u) (t : Tile m r h v) (cost : u+v ≤ w) :
    Tile l r h w := by
  refine ⟨s.left, t.right, s.order.trans t.order, fun x hx => ?_, ?_⟩
  · rcases le_total x m with q|q
    · exact s.height x ⟨hx.1,q⟩
    · exact t.height x ⟨q,hx.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (integrable s.left s.right s.order) (integrable t.left t.right t.order)]
  exact (add_le_add s.area t.area).trans cost

theorem Tile.extend (s : Tile l r h u) (hh : h ≤ h') (hu : u ≤ v) :
    Tile l r h' v :=
  ⟨s.left,s.right,s.order,fun x hx => (s.height x hx).trans hh,s.area.trans hu⟩

theorem Tile.restrict (s : Tile l r h u) (hm : m ∈ Icc l r) : Tile m r h u := by
  refine ⟨s.left.trans hm.1,s.right,hm.2,fun x hx => s.height x ⟨hm.1.trans hx.1,hx.2⟩,?_⟩
  have pos : 0 ≤ᵐ[volume.restrict (Ioc l r)] densityE := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact density_nonneg (show x ∈ Icc 0 (1/2:ℝ) from ⟨s.left.trans hx.1.le, hx.2.trans s.right⟩)
  exact (intervalIntegral.integral_mono_interval hm.1 hm.2 le_rfl pos
    (integrable s.left s.right s.order)).trans s.area

def primitive (a b x : ℝ) := x/2 + a*x^2/2 + b*x^3/3

theorem area_eq (a b l r : ℝ) :
    (∫ x in l..r, cap a b x) = primitive a b r - primitive a b l := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    unfold primitive cap
    convert (((hasDerivAt_id' x).div_const 2).add
      ((((hasDerivAt_id' x).pow 2).const_mul a).div_const 2)).add
        ((((hasDerivAt_id' x).pow 3).const_mul b).div_const 3) using 1
    ring
  · exact (show Continuous (cap a b) by unfold cap; fun_prop).intervalIntegrable _ _

theorem upper (hb : 0 ≤ b) (hr : l < r) (hx : x ∈ Icc l r)
    (L : cap a b l ≤ h) (R : cap a b r ≤ h) : cap a b x ≤ h := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hr)
  have t := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.1)
    (sub_nonneg.mpr hx.2)) (mul_nonneg (sub_nonneg.mpr hr.le) hb)
  unfold cap at *
  have Lm := mul_le_mul_of_nonneg_left L (sub_nonneg.mpr hx.2)
  have Rm := mul_le_mul_of_nonneg_left R (sub_nonneg.mpr hx.1)
  linarith only [Lm, Rm, t]

theorem tile {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Sq ι} (L : Support A B a b l) (R : Support A B a b r)
    (hl : 0 < l) (hr : r < 1/2) (ord : l < r) (hb : 0 ≤ b)
    (L' : cap a b l ≤ h) (R' : cap a b r ≤ h)
    (cost : primitive a b r - primitive a b l ≤ u) : Tile l r h u := by
  have g (x : ℝ) (hx : x ∈ Icc l r) : densityE x ≤ cap a b x :=
    (L.interpolate R ord hx).density (hl.trans_le hx.1) (hx.2.trans_lt hr)
  refine ⟨hl.le,hr.le,ord.le,fun x hx => (g x hx).trans (upper hb ord hx L' R'),?_⟩
  rw [← area_eq] at cost
  exact (intervalIntegral.integral_mono_on ord.le (integrable hl.le hr.le ord.le)
    ((show Continuous (cap a b) by unfold cap; fun_prop).intervalIntegrable _ _) g).trans cost

/-- The quadratic consequence of a preceding zero, with no numerical witness needed. -/
theorem start {p f : ℝ} (hf : 0 < f) (hp : f ≤ p) (hz : densityE p = 0)
    (ord : p ≤ l) (hl : l ≤ 1/2) (top : (l-f)^2/(2*f^2) ≤ h)
    (cost : (l-f)^3/(6*f^2) ≤ u) : Tile p l h u := by
  have pd := hf.trans_le hp
  have g (x : ℝ) (hx : x ∈ Icc p l) : densityE x ≤ (x-f)^2/(2*f^2) := by
    have X : x ∈ Icc 0 (1/2 : ℝ) := ⟨pd.le.trans hx.1,hx.2.trans hl⟩
    have d := density_at_zero X ⟨pd.le,ord.trans hl⟩ hz
    rw [← neg_sub,neg_sq] at d
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ densityE x * (2*p^2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.le hp _) (by norm_num)) (density_nonneg X)
      _ ≤ (x-p)^2 := by rwa [mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (sub_nonneg.mpr hx.1) (sub_le_sub_left hp x) _
  refine ⟨pd.le,hl,ord,fun x hx => ?_,?_⟩
  · apply (g x hx).trans
    exact (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr (hp.trans hx.1)) (sub_le_sub_right hx.2 f) _)
      (by positivity)).trans top
  apply (intervalIntegral.integral_mono_on ord (integrable pd.le hl ord)
    ((show Continuous (fun x : ℝ => (x-f)^2/(2*f^2)) by fun_prop).intervalIntegrable _ _) g).trans
  have v : (∫ x in p..l, (x-f)^2/(2*f^2)) =
      (l-f)^3/(6*f^2) - (p-f)^3/(6*f^2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (x-f)^3/(6*f^2))
    · intro x _
      convert (((hasDerivAt_id' x).sub_const f).pow 3).div_const (6*f^2) using 1
      field_simp
      ring
    · exact (show Continuous (fun x : ℝ => (x-f)^2/(2*f^2)) by fun_prop).intervalIntegrable _ _
  rw [v]
  have z := sub_nonneg.mpr hp
  exact (sub_le_self _ (by positivity)).trans cost

end
end Theory.KitaevCut.Trial.Crown
