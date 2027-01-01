import MarkRunMany

/-!
# A supporting line of positive slope for the limiting normalized eigenvalue
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Modal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter PathGap Central MarkRun Real
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a r s t p q K x y α β d h g z w v δ ε ξ η : ℝ}
variable {u : Config n} {T : Finset (Fin (n+3))}

def bulk (x : ℝ) := 1-2*densityE ((1-x)/2)

structure Contact (a x g : ℝ) : Prop where
  left : 0 < a
  inner : x ∈ Ioo a (1/12:ℝ)
  high : 3/4 ≤ bulk x
  rate : g ∈ Ioc (0:ℝ) (1/20)
  tangent : ∀ y ∈ Icc a (1/12:ℝ), bulk y ≤ bulk x * (1+g*(y-x))

theorem inside (hx : x ∈ Icc (0:ℝ) (1/12)) : (1-x)/2 ∈ Icc (0:ℝ) (1/2) :=
  ⟨by linarith [hx.2],by linarith [hx.1]⟩

theorem touch (ha : α ∈ Icc (23/50:ℝ) (1/2)) (hz : densityE α = 0)
    (hb : β ∈ Ico α (1/2:ℝ)) (he : 0 < densityE β) :
    ∃ x g, Contact (1-2*β) x g := by
  let d := min (1/100:ℝ) (densityE β)
  let f := fun y : ℝ => densityE ((1-y)/2) + d*y
  have hd : 0 < d := lt_min (by norm_num) he
  have hd1 : d ≤ 1/100 := min_le_left _ _
  have hd2 : d ≤ densityE β := min_le_right _ _
  have hl : 0 < 1-2*β := by linarith [hb.2]
  have hi : 1-2*α ∈ Icc (1-2*β) (1/12:ℝ) :=
    ⟨by linarith [hb.1],by linarith [ha.1]⟩
  have hc : ContinuousOn f (Icc (1-2*β) (1/12:ℝ)) := by
    refine ContinuousOn.add ?_ ((continuousOn_const (c := d)).mul continuousOn_id)
    exact density_continuous.comp (f := fun y => (1-y)/2) (by fun_prop)
      (fun y hy => inside ⟨hl.le.trans hy.1,hy.2⟩)
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn ⟨_,hi⟩ hc
  have ht := hm hi
  change f x ≤ f (1-2*α) at ht
  unfold f at ht
  rw [show (1-(1-2*α))/2 = α by ring,hz,zero_add] at ht
  have hw : densityE ((1-x)/2) + d*x < d/12 := by nlinarith only [ha.1,hd,ht]
  have hn := density_nonneg (inside ⟨hl.le.trans hx.1,hx.2⟩)
  have hu : x < 1/12 := by nlinarith only [hw,hn,hd]
  have hv : 1-2*β < x := by
    apply lt_of_le_of_ne hx.1
    intro h
    rw [← h,show (1-(1-2*β))/2 = β by ring] at hw
    linarith only [hw,hd,hd2,mul_pos hd hl]
  have hg : 3/4 ≤ bulk x := by
    unfold bulk
    linarith only [hw,hd1,mul_pos hd (hl.trans hv)]
  have hp : 0 < bulk x := by linarith
  refine ⟨x,2*d/bulk x,hl,⟨hv,hu⟩,hg,
    ⟨by positivity,(div_le_iff₀ hp).mpr (by linarith)⟩,?_⟩
  intro y hy
  have hy' := hm hy
  change f x ≤ f y at hy'
  unfold f at hy'
  rw [mul_add,mul_one,← mul_assoc,mul_div_cancel₀ _ hp.ne']
  unfold bulk
  linarith only [hy']

end
end Theory.KitaevPauli.Ring.Modal
