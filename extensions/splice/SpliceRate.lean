import SpliceCriterion

/-!
# Recovering the bulk density from one-pin values
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Splice
open Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}
open KitaevPauli KitaevBlock UnsolvedTargets.Kitaev
variable {α : ℝ}

theorem upper_trial (he : 0 < e) {u : Cube n → ℝ} (hu : Good (arm e n) u s) :
    q (A e n) u ≤ (s+1)^2 := by
  have hA : A e n = arm e n + T n := by unfold A arm; abel
  have hd := dot_self_nonneg (u - T n *ᵥ u)
  have hp := he.trans_le (signed_lower he hu)
  rw [q,hA,add_mulVec,hu.eig]
  simp only [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,
    dotProduct_smul,smul_dotProduct,smul_eq_mul,unit_image (site he n).tsym
    (site he n).tsq,hu.unit] at hd ⊢
  linarith only [mul_nonneg hp.le hd]

theorem lower_trial (he : 0 < e) {u : Cube n → ℝ} (hu : Good (arm e n) u s)
    (hs : 1 ≤ s) (w : Cube n → ℝ) :
    (s-1)^2 * (w ⬝ᵥ w) ≤ q (A e n) w := by
  have hA : A e n = arm e n + T n := by unfold A arm; abel
  have hd := dot_self_nonneg (arm e n *ᵥ w + s • (T n *ᵥ w))
  have hh := hu.least w
  unfold q at hh
  rw [q,hA,add_mulVec]
  apply (mul_le_mul_iff_right₀ (show 0 < s by linarith)).mp
  simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,unit_image (site he n).tsym (site he n).tsq] at hd ⊢
  linarith only [hd,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hs)]

theorem lower_cut (he : 0 < e) (hr : 1-α = α*(1+e))
    {u : Cube n → ℝ} (hu : Good (arm e n) u s) (hs : 1 ≤ s) :
    (α^2/2) * (s-1)^2 ≤ cutE α (n+1) := by
  obtain ⟨w,hw,hq⟩ := cut_attained he hr n
  have pos := (dot_self_nonneg w).lt_of_ne fun h => hw (dot_self_eq_zero' h.symm)
  apply (mul_le_mul_iff_left₀ pos).mp
  rw [← hq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (lower_trial he hu hs w) (by positivity)

theorem finite_error (he : 0 < e) (ha : α ∈ Icc (0:ℝ) (1/2))
    (hr : 1-α = α*(1+e)) {u : Cube n → ℝ} (hu : Good (arm e n) u s) :
    |√(2*densityE α) * √((n:ℝ)+1) - α*s| ≤ 2 := by
  have hs := he.trans_le (signed_lower he hu)
  have ha0 := ha.1
  have hn := density_nonneg ha
  have h := cut_bounds ha (n := n+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one] at h
  let b := √(2*densityE α) * √((n:ℝ)+1)
  have hb : 0 ≤ b := by unfold b; positivity
  have hsq : b^2 = 2*densityE α * ((n:ℝ)+1) := by
    unfold b
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  change |b - α*s| ≤ 2
  apply abs_le.mpr
  constructor
  · by_contra! hh
    have hs' : 1 ≤ s := by
      by_contra! bad
      linarith [ha.2,mul_le_mul_of_nonneg_left bad.le ha0]
    have hg : (b+3/2)^2 < (α*(s-1))^2 :=
      pow_lt_pow_left₀ (by linarith [ha.2]) (by positivity) (by norm_num)
    have h2 : √2 * α ≤ 1 := by
      have : √2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      linarith [mul_le_mul_of_nonneg_right this ha0,ha.2]
    linarith only [hsq,h.1,hg,h2,hb,lower_cut he hr hu hs',sq_nonneg α]
  · have up := (cut_trial hr hu.unit).trans
      (mul_le_mul_of_nonneg_left (upper_trial he hu) (by positivity : 0 ≤ α^2/2))
    have ru : b^2 ≤ (α*(s+2))^2 := by
      linarith only [h.2,up,hsq,sq_nonneg α,show 0 ≤ α^2*s by positivity]
    have hb' : b ≤ α*(s+2) := le_of_sq_le_sq ru (by positivity)
    linarith [ha.2]

end
end Theory.KitaevCut.Splice
