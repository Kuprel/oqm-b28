import ArmPairMass

/-! Bulk implications of the two parity equations. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmPair
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

theorem eventually_next {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ n in atTop, P (n+1) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  exact eventually_atTop.2 ⟨m,fun n hn => hm (n+1) (by omega)⟩

theorem cut_bound (h : Coupled t s u v) (ht : 0 < t) (hs : 0 < s) :
    u ⬝ᵥ (arm t n *ᵥ v) ≤ s := by
  have hy : u ⬝ᵥ u ≤ 1 := by linarith only [h.unit,dot_self_nonneg v]
  apply (upper h).trans
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ ht.le) (dot_self_nonneg u)).trans
    (mul_le_of_le_one_right hs.le hy)

variable (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
include hp

theorem edge_necessary (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∀ᶠ n in atTop, ∃ t ∈ band, ∃ u v : V n, Coupled t (2+t) u v ∧
      cone t 0 u ∧ cone t 0 v ∧ (∀ i, parity n i = -1 → (arm t n *ᵥ v) i = 0) ∧
      (2+2*t)*mix u v < u ⬝ᵥ (arm t n *ᵥ v) := by
  have hr : ∀ x ∈ band, 0 < 2+1*x ∧ 1/2 ≤ (2+1*x)^2 := by
    intro x hx
    have := hx.1
    constructor <;> nlinarith
  filter_upwards [eventually_next (ArmBarrier.affine_necessary hp h hr)] with n hn
  obtain ⟨t,ht,w,hw,hz⟩ := hn
  rw [one_mul] at hw
  have ht' : 0 < t := lt_trans (by norm_num) ht.1
  have hc := sections ht' hw
  obtain ⟨hl,hr'⟩ := cones ht' le_rfl hc (K:=0) (by linarith)
  exact ⟨t,ht,_,_,hc,hl,hr',at_edge hc,forced_edge ht' hw hz⟩

theorem necessary (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0)
    (K B : ℝ) (hb : 0 ≤ B) :
    ∀ᶠ n in atTop, ∃ t ∈ band, ∃ u v : V n, ∃ s > 2+t, Coupled t s u v ∧
      cone t K u ∧ cone t K v ∧ (∀ i, 0 < (arm t n *ᵥ u) i ∧ 0 < (arm t n *ᵥ v) i) ∧
      mix u v < -B*(u ⬝ᵥ (arm t n *ᵥ v)) := by
  filter_upwards [eventually_next (strong hp h (2*B) 0 (max 3 (K+6)))] with n hn
  obtain ⟨t,ht,w,s,hw,hs,hg⟩ := hn
  obtain ⟨ht₁,ht₂⟩ := ht
  obtain ⟨hs₁,hs₂⟩ := max_lt_iff.1 hs
  have ht' : 0 < t := by linarith
  have hs' : 2+t < s := by linarith
  have hs₀ : 0 < s := by linarith
  have hk : K ≤ s^2-(2+t)^2 := by nlinarith [sq_nonneg (s-1/2)]
  have hc := sections ht' hw
  obtain ⟨hl,hr⟩ := cones ht' hs'.le hc hk
  refine ⟨t,⟨ht₁,ht₂⟩,_,_,s,hs',hc,hl,hr,strictly_inside ht' hs' hc,?_⟩
  apply (forced ht' hs₀ hw (K:=B*s) (by linarith only [hg])).trans_le
  rw [← neg_mul]
  exact mul_le_mul_of_nonpos_left (cut_bound hc ht' hs₀) (neg_nonpos.mpr hb)

theorem single (K B : ℝ) (hb : 0 ≤ B)
    (hc : ∃ᶠ n in atTop, ∀ t ∈ band, ∀ u v : V n,
      cone t K u → cone t K v → -B*(u ⬝ᵥ (arm t n *ᵥ v)) ≤ mix u v) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra h
  obtain ⟨n,hn,t,ht,u,v,_,_,_,hu,hv,_,hbad⟩ :=
    (hc.and_eventually (necessary hp h K B hb)).exists
  exact hbad.not_ge (hn t ht u v hu hv)

theorem single_edge (hc : ∃ᶠ n in atTop, ∀ t ∈ band, ∀ u v : V n,
    cone t 0 u → cone t 0 v → (∀ i, parity n i = -1 → (arm t n *ᵥ v) i = 0) →
      u ⬝ᵥ (arm t n *ᵥ v) ≤ (2+2*t)*mix u v) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra h
  obtain ⟨n,hn,t,ht,u,v,_,hu,hv,he,hbad⟩ :=
    (hc.and_eventually (edge_necessary hp h)).exists
  exact hbad.not_ge (hn t ht u v hu hv he)

end
end Theory.KitaevCut.ArmPair
