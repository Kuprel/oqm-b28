import CrowdingRepeat

/-!
# A lower bound for the number of distinct coefficients
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Crowding
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {u v : Vec n} {x y w d g M : ℝ}

variable {l : ℕ} {S : Finset ℕ}

theorem squares (ha : 0 < a) (hab : a < b) :
    ∃ r s : ℝ, 0 < r ∧ r < s ∧ a < r^2 ∧ s^2 < b := by
  obtain ⟨x,hx,hb⟩ := exists_between hab
  obtain ⟨y,hy,hyb⟩ := exists_between hb
  have hp := ha.trans hx
  exact ⟨Real.sqrt x,Real.sqrt y,Real.sqrt_pos.mpr hp,Real.sqrt_lt_sqrt hp.le hy,
    by rwa [Real.sq_sqrt hp.le],by rwa [Real.sq_sqrt (hp.trans hy).le]⟩

theorem abundant (hn : 0 < n) (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k l : ℕ) (S : Finset ℕ), 3 ≤ k →
      (∀ i ∈ S, i ≤ 2*k) →
      (∀ t ∈ Icc a b, Sized n k l t) →
      (∀ t ∈ Icc a b, ∃ i ∈ S, Heavy n k i t) →
      (k:ℝ) ≤ C*(S.card:ℝ)^2*Real.log k := by
  obtain ⟨r,s,hr,hrs,har,hsb⟩ := squares ha hab
  obtain ⟨δ,hδ,hc⟩ := curvature hn ha b (ha.trans hab)
  let d := δ*(s-r)^2
  have hd : 0 < d := mul_pos hδ (sq_pos_of_pos (sub_pos.mpr hrs))
  refine ⟨6*(1+d)/d,by positivity,fun k l S hk hS hu hv => ?_⟩
  have hp : ∀ x ∈ Icc r s, ∃ i ∈ S, Heavy n k i (x^2) := by
    intro x hx
    exact hv _ ⟨har.le.trans (pow_le_pow_left₀ hr.le hx.1 2),
      (pow_le_pow_left₀ (hr.le.trans hx.1) hx.2 2).trans hsb.le⟩
  obtain ⟨hN,x,y,hx,hxy,hy,hgap,i,hi,h1,h2⟩ := repeat_heavy hrs hp
  have hp' := hr.trans_le hx
  have hq := hp'.trans hxy
  have ht : a < x*y := har.trans_le (by
    rw [sq]; exact mul_le_mul hx (hx.trans hxy.le) hr.le hp'.le)
  have ht' : x*y ≤ b := le_trans (by
    rw [sq]; exact mul_le_mul (hxy.le.trans hy) hy hq.le (hr.trans hrs).le) hsb.le
  have h0 := Nat.cast_pos (α:=ℝ) |>.mpr hN
  have he : d/(S.card:ℝ)^2 ≤ δ*(y-x)^2 := by
    rw [show d = δ*(s-r)^2 from rfl,mul_div_assoc,← div_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hrs.le) h0.le) hgap 2) hδ.le
  have hh := (mul_le_mul_of_nonneg_right (add_le_add_right he 1)
    (sq_nonneg _)).trans (hc x y hp' hq ht ht')
  apply gap_cost hk hd
  · exact one_le_pow₀ (show (1:ℝ) ≤ S.card by exact_mod_cast hN)
  exact collision hk (hS i hi) hp' hq h1 h2 (hu _ ⟨ht.le,ht'⟩) (by positivity) hh

end
end Theory.KitaevCut.Crowding
