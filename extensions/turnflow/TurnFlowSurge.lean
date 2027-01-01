import TurnFlowSquare

/-!
# What a summable sequence of positive root increments would force
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.TurnFlow
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {u y w : V n} {v : V (n+1)} {K c b : ℝ}


open Turn KinkSquare


def highFlux (K : ℝ) (u : V n) (v : V (n+1)) : Prop :=
  K * ((n:ℝ)+1) * (u ⬝ᵥ added v) < flux u ⬝ᵥ added v

def highLoss (K : ℝ) (u : V n) (v : V (n+1)) : Prop :=
  (T n *ᵥ (direction n *ᵥ u)) ⬝ᵥ added v <
    -(K * ((n:ℝ)+1) * (u ⬝ᵥ added v))

theorem high (hc : 0 < c) (hct : c ≤ t) (htr : t < r)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0)
    (hs : severe n (K/(c*c)) t r u v) : highFlux K u v := by
  have ht := hc.trans_le hct
  have hr := ht.trans htr
  have hp := added_pos ht hr hu hv
  have hk := hs.2.1
  have e : K*((n:ℝ)+1)*(u ⬝ᵥ added v) <
      c*c*(-((direction n *ᵥ u) ⬝ᵥ kept v)) := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ (mul_pos hc hc)] at hk
    rwa [mul_comm (c*c)]
  have h₁ : c*c ≤ r*t := mul_le_mul (hct.trans htr.le) hct hc.le hr.le
  have h₂ := neg_pos.mpr (rising_pair ht htr hu hv)
  have h₃ := mul_le_mul_of_nonneg_right h₁ h₂.le
  rw [highFlux,product hr hu hv]
  apply e.trans_le
  exact h₃.trans (mul_le_mul_of_nonneg_left
    (by linarith only [mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) hp.le]) (mul_pos hr ht).le)

theorem negative (ht : 0 < t) (htr : t < r) (hr : r ≤ 1) (hK : 0 ≤ K)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0)
    (h : highFlux (4+2*K) u v) : highLoss K u v := by
  have ha := added_pos ht (ht.trans htr) hu hv
  have hb := upper hu (y := added v) (fun i => hv.nonneg (Sum.inr i))
  unfold highFlux at h
  unfold highLoss
  by_contra! hbad
  have h₁ := mul_le_mul_of_nonneg_left hbad (show 0 ≤ 2*t by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (htr.le.trans hr)
    (show 0 ≤ K*((n:ℝ)+1)*(u ⬝ᵥ added v) by positivity)
  linarith only [ha,hb,h,h₁,h₂]

def witness (K : ℝ) (n : ℕ) : Prop :=
  ∃ (t r : ℝ) (u : V n) (v : V (n+1)), 0 < t ∧ t < r ∧ r ≤ 1 ∧
    t ∈ Ioo (firstRoot n) (lastRoot n) ∧
    r ∈ Ioo (firstRoot (n+1)) (lastRoot (n+1)) ∧
    Good (D t n) u 0 ∧ Good (D r (n+1)) v 0 ∧
    u ⬝ᵥ (direction n *ᵥ u) ≤ 0 ∧ v ⬝ᵥ (direction (n+1) *ᵥ v) ≤ 0 ∧
    highFlux (4+2*K) u v ∧ highLoss K u v

theorem rare {N : ℕ} {z : ℕ → ℝ} (h : Chain N b z) (hK : 0 ≤ K) :
    Summable (harmonic {n | ¬ witness K n}) := by
  obtain ⟨x,hx⟩ := h.unit_vectors
  have hc := (h.root 0).1
  have hq : 0 ≤ (4+2*K)/(z 0*z 0) := by positivity
  apply h.exceptional (fun j => (hx j).1) hq
  intro j no hs
  have ht := (h.root j).1
  have htr := h.grows j.lt_succ_self
  have hr := h.bounded (j+1)
  have hf := high hc (h.grows.monotone (Nat.zero_le j)) htr (hx j).1 (hx (j+1)).1 hs
  exact no ⟨_,_,_,_,ht,htr,hr,h.inside j,h.inside (j+1),(hx j).1,(hx (j+1)).1,
    (hx j).2,(hx (j+1)).2,hf,negative ht htr hr hK (hx j).1 (hx (j+1)).1 hf⟩

end
end Theory.KitaevCut.TurnFlow
