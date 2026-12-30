import PropagationGap

/-!
# A fixed rational coupling near a return to zero

In a counterexample one can choose this coupling before specifying
how small the energy at its neighbor must be.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Propagation
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

theorem near_zero (hx : rootLimit < x) (hxy : x < lastLimit) (hx' : 0 < limit x)
    (hd : 0 < d) :
    ∃ a b : ℝ, x ≤ a ∧ a < b ∧ b ≤ lastLimit ∧ b-a < d ∧
      0 < limit a ∧ limit b = 0 := by
  have hz := (limit_zero_iff (rootLimit_mem.1.trans_lt (hx.trans hxy))).mpr lastLimit_zero
  obtain ⟨m,hm⟩ := exists_nat_gt ((lastLimit-x)/(d/2))
  have h := (div_lt_iff₀ (by positivity : 0 < d/2)).mp hm
  clear hm
  induction m generalizing x with
  | zero => rw [Nat.cast_zero] at h;linarith
  | succ m ih =>
    rw [Nat.cast_succ] at h
    by_cases he : lastLimit-x < d
    · exact ⟨x,lastLimit,le_rfl,hxy,le_rfl,he,hx',hz⟩
    let y := x+d/2
    have hy : x < y := by unfold y;linarith
    have he' : y < lastLimit := by unfold y;linarith
    rcases lt_or_ge 0 (limit y) with hy'|hy'
    · obtain ⟨a,b,ha,hab,hb,hc,ha',hb'⟩ := ih (hx.trans hy) he' hy'
        (by unfold y;linarith only [h])
      exact ⟨a,b,hy.le.trans ha,hab,hb,hc,ha',hb'⟩
    · exact ⟨x,y,le_rfl,hy,he'.le,by unfold y;linarith,hx',
        le_antisymm hy' (sq_nonneg _)⟩

theorem fixed_rational
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0)
    (hd : 0 < d) :
    ∃ a : ℚ, rootLimit < (a:ℝ) ∧ 0 < bulk a ∧
      ∀ z : ℝ, 0 < z → ∃ b : ℚ, (a:ℝ) < b ∧ (b:ℝ) < lastLimit ∧
        (b:ℝ)-a < d ∧ limit b < z := by
  obtain ⟨t,ht,hu⟩ := positive_interior hp fail
  obtain ⟨x,y,hx,hxy,hy,hg,he,hz⟩ := near_zero ht.1 ht.2 hu hd
  have hx₀ := rootLimit_mem.1.trans_lt (ht.1.trans_le hx)
  obtain ⟨ε,hε,ne⟩ := Metric.eventually_nhds_iff.mp
    ((Boundary.continuous_at hx₀).eventually (lt_mem_nhds he))
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (lt_min hxy
    (show x < x+ε by linarith))
  obtain ⟨ha₁,ha₂⟩ := lt_min_iff.mp ha'
  have hp' : 0 < limit a := ne (y := (a:ℝ)) (by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ha)];linarith only [ha₂])
  have ha₀ := hx₀.trans ha
  have hpa : 0 < bulk a := (nonnegative ha₀).lt_of_ne
    (fun h => hp'.ne' ((limit_zero_iff ha₀).mpr h.symm))
  refine ⟨a,(ht.1.trans_le hx).trans ha,hpa,fun z hz' => ?_⟩
  obtain ⟨δ,hδ,nf⟩ := Metric.eventually_nhds_iff.mp
    ((Boundary.continuous_at (hx₀.trans hxy)).eventually (gt_mem_nhds (hz.trans_lt hz')))
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (max_lt ha₁ (show y-δ < y by linarith))
  obtain ⟨hb₁,hb₂⟩ := max_lt_iff.mp hb
  refine ⟨b,hb₁,hb'.trans_le hy,by linarith only [ha,hb',hg],?_⟩
  apply nf (y := (b:ℝ))
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hb')]
  linarith only [hb₂]

end
end Theory.KitaevCut.Propagation
