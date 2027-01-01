import ArmDropTrial

/-! Minimize over the parameter and the unit sphere together. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmDrop
open Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}

def cost (K c x E : ℝ) := Real.exp (2*K*x) * (E+c)

theorem cost_mono (K c x : ℝ) : Monotone (cost K c x) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (add_le_add_left h _) (Real.exp_pos _).le

theorem compact_min {α : Type} [TopologicalSpace α] {U : Set α} (hc : IsCompact U)
    {f : ℝ × α → ℝ} (hf : Continuous f) (hne : U.Nonempty) (hab : a ≤ b) :
    ∃ t ∈ Icc a b, ∃ w ∈ U, ∀ x ∈ Icc a b, ∀ v ∈ U, f (t,w) ≤ f (x,v) := by
  have hne' : (Icc a b ×ˢ U).Nonempty := (nonempty_Icc.mpr hab).prod hne
  obtain ⟨⟨t,w⟩,hmem,hmin⟩ := (isCompact_Icc.prod hc).exists_isMinOn hne' hf.continuousOn
  exact ⟨t,hmem.1,w,hmem.2,fun x hx v hv => hmin (show (x,v) ∈ Icc a b ×ˢ U from ⟨hx,hv⟩)⟩

theorem cost_continuous (n : ℕ) (K c : ℝ) :
    Continuous (fun z : ℝ × (Cube n → ℝ) => cost K c z.1 (q (arm z.1 n) z.2)) := by
  have h := trial_continuous n
  unfold cost
  fun_prop

theorem minimize (ha : 0 < a) (hab : a ≤ b) (n : ℕ) (K c : ℝ) :
    ∃ t ∈ Icc a b, ∃ u s, Good (arm t n) u s ∧
      ∀ x ∈ Icc a b, ∀ v : Cube n → ℝ, v ⬝ᵥ v = 1 →
        cost K c t (s^2) ≤ cost K c x (q (arm x n) v) := by
  obtain ⟨v₀,_,hv₀⟩ := exists_arm ha n
  obtain ⟨t,ht,w,hw,hmin⟩ := compact_min sphere_compact (cost_continuous n K c) ⟨v₀,hv₀.unit⟩ hab
  obtain ⟨u,s,hu⟩ := exists_arm (ha.trans_le ht.1) n
  refine ⟨t,ht,u,s,hu,fun x hx v hv => ?_⟩
  have h := hu.least w
  rw [show w ⬝ᵥ w = 1 from hw,mul_one] at h
  exact ((cost_mono K c t) h).trans
    (hmin x hx v hv)

theorem drop (ha : 0 < a) (hab : a ≤ b)
    (hu : Good (arm a n) u s) (hv : Good (arm b n) v r)
    (hd : cost K c b (r^2) < cost K c a (s^2)) :
    ∃ t ∈ Ioc a b, ∃ w z, Good (arm t n) w z ∧
      ∀ x ∈ Icc a b, cost K c t (z^2) ≤ cost K c x (q (arm x n) w) := by
  obtain ⟨t,ht,w,z,hw,hmin⟩ := minimize ha hab n K c
  have hn : a < t := by
    apply lt_of_le_of_ne ht.1
    rintro rfl
    have hl := hu.least w
    rw [hw.unit,mul_one,at_point hw] at hl
    have hr := hmin b ⟨hab,le_rfl⟩ v hv.unit
    rw [at_point hv] at hr
    exact hd.not_ge (((cost_mono K c _) hl).trans hr)
  exact ⟨t,⟨hn,ht.2⟩,w,z,hw,fun x hx => hmin x hx w hw.unit⟩

end
end Theory.KitaevCut.ArmDrop
