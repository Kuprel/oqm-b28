import BoundaryGrid
import RelativeDrop

/-!
# A local comparison may use two fixed rational couplings

If the density is positive somewhere before its rightmost zero in
the variable t, any fixed multiplicative comparison fails even for
arbitrarily close positive rationals.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Boundary
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

theorem small_pair (hx : rootLimit < x) (hxy : x < lastLimit) (hx' : 0 < limit x)
    (hK : 0 ≤ K) (hd : 0 < d) :
    ∃ a b : ℝ, x ≤ a ∧ a < b ∧ b ≤ lastLimit ∧ b-a < d ∧ K*limit b < limit a := by
  have hz := (limit_zero_iff (rootLimit_mem.1.trans_lt (hx.trans hxy))).mpr lastLimit_zero
  obtain ⟨m,hm⟩ := exists_nat_gt ((lastLimit-x)/(d/2))
  have h := (div_lt_iff₀ (by positivity : 0 < d/2)).mp hm
  clear hm
  induction m generalizing x with
  | zero => rw [Nat.cast_zero] at h;linarith
  | succ m ih =>
    rw [Nat.cast_succ] at h
    by_cases he : lastLimit-x < d
    · exact ⟨x,lastLimit,le_rfl,hxy,le_rfl,he,by rw [hz,mul_zero];exact hx'⟩
    let y := x+d/2
    have hy : x < y := by unfold y;linarith
    have he' : y < lastLimit := by unfold y;linarith
    rcases lt_or_ge 0 (limit y) with hy'|hy'
    · obtain ⟨a,b,ha,hab,hb,hc,h'⟩ := ih (hx.trans hy) he' hy'
        (by unfold y;linarith only [h])
      exact ⟨a,b,hy.le.trans ha,hab,hb,hc,h'⟩
    · exact ⟨x,y,le_rfl,hy,he'.le,by unfold y;linarith,
        (mul_nonpos_of_nonneg_of_nonpos hK hy').trans_lt hx'⟩

theorem continuous_at (ht : 0 < t) : ContinuousAt limit t :=
  (Relative.continuous_limit (a := t/2) (b := t+1) (by positivity)).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

theorem rational_pair
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0)
    (hK : 0 ≤ K) (hd : 0 < d) :
    ∃ a b : ℚ, rootLimit < (a:ℝ) ∧ (a:ℝ) < b ∧ (b:ℝ) < lastLimit ∧
      (b:ℝ)-a < d ∧ K*limit b < limit a := by
  obtain ⟨t,ht,hu⟩ := positive_interior hp fail
  obtain ⟨x,y,hx,hxy,hy,hg,he⟩ := small_pair ht.1 ht.2 hu hK hd
  have hx₀ := rootLimit_mem.1.trans_lt (ht.1.trans_le hx)
  obtain ⟨ε,hε,ne⟩ := Metric.eventually_nhds_iff.mp
    ((continuous_at hx₀).eventually (lt_mem_nhds he))
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (lt_min hxy
    (show x < x+ε by linarith))
  obtain ⟨ha₁,ha₂⟩ := lt_min_iff.mp ha'
  have he' : K*limit y < limit a := ne (y := (a:ℝ)) (by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ha)]
    linarith only [ha₂])
  have hc : ContinuousAt (fun z => K*limit z) y :=
    continuousAt_const.mul (continuous_at (hx₀.trans hxy))
  obtain ⟨δ,hδ,nf⟩ := Metric.eventually_nhds_iff.mp
    (hc.eventually (gt_mem_nhds he'))
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (max_lt ha₁
    (show y-δ < y by linarith))
  obtain ⟨hb₁,hb₂⟩ := max_lt_iff.mp hb
  refine ⟨a,b,(ht.1.trans_le hx).trans ha,hb₁,hb'.trans_le hy,
    by linarith only [ha,hb',hg],?_⟩
  apply nf (y := (b:ℝ))
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hb')]
  linarith only [hb₂]

end
end Theory.KitaevCut.Boundary
