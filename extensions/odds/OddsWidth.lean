import OddsReadout

/-!
# The length of the largest sign reversal and the separation of the endpoints
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Odds
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band Moving
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

def amplitude (v : ℕ × ℕ) := share v.2 (right v.1 v.2 - left v.1 v.2)

theorem amplitude_eq (v : ℕ × ℕ) : amplitude v = max (late v - early v) 0 := by
  rcases le_total (left v.1 v.2) (right v.1 v.2) with h|h
  · have hp : early v ≤ late v :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)
    rw [max_eq_left (sub_nonneg.mpr hp),amplitude,late,early,share,share,share,
      Nat.cast_sub h,sub_div]
  have hp : late v ≤ early v :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)
  rw [max_eq_right (sub_nonpos.mpr hp),amplitude,Nat.sub_eq_zero_of_le h]
  simp [share]

theorem amplitude_limit :
    Tendsto amplitude sizes (𝓝 (Zoom.rate lastLimit-Zoom.rate rootLimit)) := by
  have hh := (late_limit.sub early_limit).max (tendsto_const_nhds (x:=(0:ℝ)))
  rw [max_eq_left (sub_nonneg.mpr between_rates)] at hh
  exact hh.congr (fun v => (amplitude_eq v).symm)

theorem separation (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    Tendsto amplitude sizes (𝓝 (4*(1/(2+rootLimit)-p))) := by
  have he : Zoom.rate lastLimit - Zoom.rate rootLimit = 4*(1/(2+rootLimit)-p) := by
    rw [Zoom.rate_upper hp,Zoom.rate]
    have h := positions.1
    field_simp
    ring
  rw [← he]
  exact amplitude_limit

theorem narrow_iff (hk : 0 < k) (hM : 0 < M) :
    M*((right n k-left n k:ℕ):ℝ) < k ↔ amplitude (n,k) < 1/M := by
  rw [amplitude,share]
  change M * ((right n k-left n k:ℕ):ℝ) < (k:ℝ) ↔ ((right n k-left n k:ℕ):ℝ)/k < 1/M
  rw [div_lt_div_iff₀ (by positivity) hM,one_mul,mul_comm]

def Narrow (B n k : ℕ) := B*(right n k-left n k) < k

theorem narrow (hk : 0 < k) (hB : 0 < m) :
    Narrow m n k ↔ amplitude (n,k) < 1/(m:ℝ) := by
  rw [← narrow_iff hk (Nat.cast_pos (α:=ℝ) |>.mpr hB),Narrow]
  exact_mod_cast Iff.rfl

end
end Theory.KitaevCut.Odds
