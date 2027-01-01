import ArmDropMatrix

/-! The first point where a unit trial value reaches a prescribed level. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmBarrier
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

theorem first_point {α : Type} [TopologicalSpace α] {U : Set α} (hc : IsCompact U)
    {f : ℝ × α → ℝ} (hf : Continuous f) {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∃ x ∈ Icc a b, ∃ v ∈ U, f (x,v) ≤ g x) :
    ∃ t ∈ Icc a b, (∃ v ∈ U, f (t,v) ≤ g t) ∧
      ∀ x ∈ Ico a t, ∀ v ∈ U, g x < f (x,v) := by
  let S := (Icc a b ×ˢ U) ∩ {z | f z ≤ g z.1}
  have hco : IsCompact S :=
    (isCompact_Icc.prod hc).inter_right (isClosed_le hf (hg.comp continuous_fst))
  have hne : S.Nonempty := by
    obtain ⟨x,hx,v,hv,he⟩ := h
    exact ⟨(x,v),⟨hx,hv⟩,he⟩
  obtain ⟨⟨t,w⟩,hw,hmin⟩ := hco.exists_isMinOn hne continuous_fst.continuousOn
  have ht : t ∈ Icc a b := hw.1.1
  refine ⟨t,ht,⟨w,hw.1.2,hw.2⟩,fun x hx v hv => lt_of_not_ge fun hl => ?_⟩
  have hy : (x,v) ∈ S := ⟨⟨⟨hx.1,hx.2.le.trans ht.2⟩,hv⟩,hl⟩
  exact hx.2.not_ge (hmin hy)

theorem adhere {F G : ℝ → ℝ} (hf : Continuous F) (hg : Continuous G)
    (ht : a < t) (h : ∀ x ∈ Ico a t, F x < G x) : F t ≤ G t := by
  have hs : closure (Ico a t) ⊆ {x | F x ≤ G x} :=
    closure_minimal (fun x hx => (h x hx).le) (isClosed_le hf hg)
  rw [closure_Ico ht.ne] at hs
  exact hs ⟨ht.le,le_rfl⟩

theorem hit (ha : 0 < a) (hab : a < b)
    {g : ℝ → ℝ} (hg : Continuous g)
    (hu : Good (arm a n) u s) (hv : Good (arm b n) v r)
    (hl : g a < s^2) (hr : r^2 ≤ g b) :
    ∃ t ∈ Ioc a b, ∃ w z, Good (arm t n) w z ∧ z^2 = g t ∧
      ∀ x ∈ Ico a t, g x < q (arm x n) w := by
  obtain ⟨t,ht,⟨w₀,hw₀,he⟩,hmin⟩ := first_point sphere_compact (trial_continuous n) hg
    ⟨b,⟨hab.le,le_rfl⟩,v,hv.unit,by simpa only [at_point hv] using hr⟩
  have hat : a < t := by
    refine ht.1.lt_of_ne (fun hh => ?_)
    subst t
    have hq := hu.least w₀
    rw [show w₀ ⬝ᵥ w₀ = 1 from hw₀,mul_one] at hq
    exact hl.not_ge (hq.trans he)
  obtain ⟨w,z,hw⟩ := exists_arm (ha.trans hat) n
  have h : ∀ x ∈ Ico a t, g x < q (arm x n) w :=
    fun x hx => hmin x hx w hw.unit
  refine ⟨t,⟨hat,ht.2⟩,w,z,hw,le_antisymm ?_ ?_,h⟩
  · have hq := hw.least w₀
    rw [show w₀ ⬝ᵥ w₀ = 1 from hw₀,mul_one] at hq
    exact hq.trans he
  · rw [← at_point hw]
    exact adhere hg ((trial_continuous n).comp (continuous_id.prodMk continuous_const)) hat h

end
end Theory.KitaevCut.ArmBarrier
