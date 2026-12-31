import TrailSchur

/-!
# At zero density the excursion rate is within one over N of one
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Trail
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Hit Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

theorem at_zero (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0) (n : ℕ) :
    1-root α n ≤ 1/(2*((n+3:ℕ):ℝ)) := by
  have hh := (abs_le.mp (root_error ha n)).1
  rw [hz,mul_zero,sub_zero,div_div] at hh
  linarith only [hh]

theorem small_gap (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0)
    (hn : 3/2 ≤ ((n+3:ℕ):ℝ)*(1-2*α)^2) :
    root α n - rate α n ≤ 1-root α n := by
  have hh := (le_div_iff₀ (by positivity)).mp (at_zero ha hz n)
  have hr := root_le_one ha n
  have hx := (rate_order ha n).2.1
  have hl : 1 ≤ ((n+3:ℕ):ℝ)*(root α n - (1-(1-2*α)^2)) := by linarith only [hh,hn]
  have ht := separation_bound ha n
  have hc : (2*α)^2 ≤ 1 := by nlinarith [ha.1,ha.2]
  exact (le_mul_of_one_le_left (sub_nonneg.mpr hx) hl).trans
    (ht.trans (mul_le_of_le_one_left (sub_nonneg.mpr hr) hc))

theorem near_one (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0)
    (hn : 3/2 ≤ ((n+3:ℕ):ℝ)*(1-2*α)^2) :
    1-1/((n+3:ℕ):ℝ) ≤ rate α n := by
  have he := at_zero ha hz n
  rw [mul_comm,← div_div] at he
  linarith only [he,small_gap ha hz hn]

theorem quarter (n : ℕ) : (1:ℝ)/4 ≤ (1-1/((n+3:ℕ):ℝ))^(n+3) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    let N := n+3
    let x : ℝ := 1-1/N
    let t : ℝ := 1/(((N:ℝ)+1)*(N-1:ℝ))
    have hN : (3:ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by unfold N;omega)
    have hq : (0:ℝ) < N := by linarith
    have hp : (0:ℝ) < (N-1:ℝ) := by linarith
    have hx : 0 ≤ x := sub_nonneg.mpr ((div_le_iff₀ hq).mpr (by linarith))
    have ht : 0 < t := by unfold t; positivity
    have ha : 1-1/((N+1:ℕ):ℝ) = x * (1+t) := by
      unfold x t
      push_cast
      field_simp
      ring
    have hb : x * (1+((N+1:ℕ):ℝ)*t) = 1 := by
      unfold x t
      push_cast
      field_simp
      ring
    change 1/4 ≤ (1-1/((N+1:ℕ):ℝ))^(N+1)
    rw [ha,mul_pow,pow_succ x,mul_assoc]
    have hu := mul_le_mul_of_nonneg_left (one_add_mul_le_pow
      (a := t) (by linarith) (N+1)) hx
    rw [hb] at hu
    exact ih.trans (le_mul_of_one_le_right (pow_nonneg hx N) hu)

theorem rate_quarter (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0)
    (hn : 3/2 ≤ ((n+3:ℕ):ℝ)*(1-2*α)^2) : 1/4 ≤ rate α n ^ (n+3) := by
  have h : 1 ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ n+3)
  exact (quarter n).trans (pow_le_pow_left₀ (sub_nonneg.mpr ((one_div_le_one_div_of_le
    zero_lt_one h).trans (by norm_num))) (near_one ha hz hn) _)

end
end Theory.KitaevPauli.Ring.Trail
