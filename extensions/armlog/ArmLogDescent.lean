import ArmLogRecord

/-! A smaller chain may change coupling and lose a constant on halving. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmLog
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

variable {L U : ℝ}
def relative (u : Cube n → ℝ) (s : ℝ) := -slope u / s

theorem ratio (hs : 0 < s) :
    R ≤ relative u s ↔ slope u ≤ -R*s := by
  rw [relative,le_div_iff₀ hs]
  constructor <;> intro h <;> linarith

variable (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
include hp

theorem jump (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1/2) (hk : 0 < K)
    (N : ℕ) (B : ℝ) :
    ∃ n > N, ∃ t ∈ band, ∃ u : Cube n → ℝ, ∃ s,
      Good (arm t n) u s ∧ s ∈ Ioo (power n x) (power n y) ∧
      B < relative u s ∧
      ∀ m < n, ∀ b ∈ band, ∀ (w : Cube m → ℝ) r,
      Good (arm b m) w r → r ∈ Ioo (power m x) (power m y) →
      relative w r + K * Real.log (size n / size m) < relative u s := by
  let A := max (B+1) (√(size N))
  have hA : 0 < A := lt_of_lt_of_le (Real.sqrt_pos.mpr (pos N)) (le_max_right _ _)
  obtain ⟨n,hn,hm⟩ := record hp h hx hxy hy hk A
  have hlt : N < n := by
    have h' := (le_max_right (B+1) _).trans_lt (lower hx hk hA hn)
    by_contra! h
    apply h'.not_ge
    exact Real.sqrt_le_sqrt (add_le_add_left (Nat.cast_le.mpr h) _)
  obtain ⟨t,ht,u,s,hu,hs,hg⟩ := hn
  have hs' : 0 < s := (Real.rpow_pos_of_pos (pos n) x).trans hs.1
  have hv := (ratio hs').mpr hg
  refine ⟨n,hlt,t,ht,u,s,hu,hs,?_,?_⟩
  · apply lt_of_lt_of_le _ hv
    apply lt_of_lt_of_le (show B < A from lt_of_lt_of_le (by linarith) (le_max_left _ _))
    exact le_add_of_nonneg_right (mul_nonneg hk.le (Real.log_nonneg
      (le_add_of_nonneg_left (by positivity : 0 ≤ (n:ℝ)))))
  · intro m hmn b hb w r hw hr
    have hr' : 0 < r := (Real.rpow_pos_of_pos (pos m) x).trans hr.1
    have hl : relative w r < A + K * Real.log (size m) :=
      lt_of_not_ge fun he => hm m hmn ⟨b,hb,w,r,hw,hr,(ratio hr').mp he⟩
    rw [Real.log_div (pos n).ne' (pos m).ne']
    linarith only [hv,hl]

theorem descend (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1/2) (hk : 0 < K)
    (N : ℕ) (B : ℝ)
    (h : ∀ n > N, ∀ t ∈ band, ∀ (u : Cube n → ℝ) s,
      Good (arm t n) u s → s ∈ Ioo (power n x) (power n y) →
      B < relative u s → ∃ m < n, ∃ b ∈ band, ∃ w : Cube m → ℝ, ∃ r,
      Good (arm b m) w r ∧ r ∈ Ioo (power m x) (power m y) ∧
      relative u s ≤ relative w r + K * Real.log (size n / size m)) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra hf
  obtain ⟨n,hn,t,ht,u,s,hu,hs,hg,hc⟩ := jump hp hf hx hxy hy hk N B
  obtain ⟨m,hm,b,hb,w,r,hw,hr,he⟩ := h n hn t ht u s hu hs hg
  exact he.not_gt (hc m hm b hb w r hw hr)

end
end Theory.KitaevCut.ArmLog
