import ArmBarrierLine

/-! A positive interval ending at a zero can be chosen arbitrarily short. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmBarrier
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

theorem ending (ha : 0 < a) (hab : a < b) (hh : 0 < bulk a) (hz : bulk b = 0) :
    ∃ d ∈ Ioc a b, bulk d = 0 ∧ ∀ x ∈ Ico a d, 0 < bulk x := by
  have hc : Continuous (fun x : ℝ => bulk (max 0 x)) :=
    bulk_continuous.comp_continuous (continuous_const.max continuous_id)
      (fun x => show 0 ≤ max (0:ℝ) x from le_max_left _ _)
  let S := Icc a b ∩ {x : ℝ | bulk (max 0 x) = 0}
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  have he : S.Nonempty := ⟨b,⟨hab.le,le_rfl⟩,by
    change bulk (max 0 b) = 0; rwa [max_eq_right (ha.trans hab).le]⟩
  obtain ⟨⟨ht,h₀⟩,hl⟩ := hs.isLeast_sInf he
  change bulk (max 0 (sInf S)) = 0 at h₀
  rw [max_eq_right (ha.le.trans ht.1)] at h₀
  have ha' : a < sInf S := ht.1.lt_of_ne fun eq => hh.ne' (eq.symm ▸ h₀)
  refine ⟨sInf S,⟨ha',ht.2⟩,h₀,fun x hx => ?_⟩
  have hx' := ha.trans_le hx.1
  have hx0 : 0 ≤ bulk x := density_nonneg
    ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 2+x)).mpr (by linarith)⟩
  refine hx0.lt_of_ne fun hzero => hx.2.not_ge (hl ⟨⟨hx.1,hx.2.le.trans ht.2⟩,?_⟩)
  change bulk (max 0 x) = 0
  rwa [max_eq_right hx'.le,eq_comm]

theorem short {d ε : ℝ} (had : a < d) (he : 0 < ε) :
    ∃ y ∈ Ioo a d, d-y < ε := by
  obtain ⟨y,hy₁,hy₂⟩ := exists_between (max_lt had (show d-ε < d by linarith))
  obtain ⟨hl,hr⟩ := max_lt_iff.mp hy₁
  exact ⟨y,⟨hl,hy₂⟩,by linarith⟩

end
end Theory.KitaevCut.ArmBarrier
