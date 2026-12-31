import BoxesAxis

/-!
# From one balanced count to a lower bound on the mass
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Boxes
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open PathGap

theorem Pass.prob (h : Pass n j) (hj : j ≤ trials n) (ha : α ∈ Ioo (0:ℝ) (1/2)) :
    Central.prob (trials n) j (1-2*α) ^ 2 ≤
      (2:ℝ)^(67*(n+3)) * mass α n (trials n) := by
  have hs := (parameter_pos ha).le
  have hc : (((n+3:ℕ):ℝ)^steps n * ((trials n).choose j : ℝ))^2 ≤
      (2:ℝ)^(67*(n+3)) * entry n (trials n) j j := by
    exact_mod_cast (show ((n+3)^steps n * (trials n).choose j)^2 ≤
      2^(67*(n+3)) * entry n (trials n) j j from h)
  have hd := front_le hs hs hj hj n
  rw [same_paths,Duo.weight] at hd
  rw [mass,← mul_div_assoc,le_div_iff₀ (pow_pos (factor_pos hs n) _)]
  calc
    _ = (((n+3:ℕ):ℝ)^steps n * ((trials n).choose j : ℝ))^2 * parameter α ^ j * parameter α ^ j := by
      rw [Central.prob,← change_variable ha.1 hj,factor,mul_pow _ _ (trials n),
        ← pow_mul (1+parameter α),mul_comm 2, pow_mul (1+parameter α),
        mul_pow,div_pow]
      have he : ((n+3:ℕ):ℝ)^trials n = (((n+3:ℕ):ℝ)^steps n)^2 := by
        rw [trials,mul_comm 2,pow_mul]
      rw [he]
      have hp : 0 < 1+parameter α := by positivity
      field_simp
    _ ≤ (2:ℝ)^(67*(n+3)) * entry n (trials n) j j * parameter α ^ j * parameter α ^ j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc ((2:ℝ)^(67*(n+3))), mul_assoc ((2:ℝ)^(67*(n+3)))]
      exact mul_le_mul_of_nonneg_left hd (by positivity)

theorem Pass.mass_lower (h : Pass n (Central.index n α)) (ha : α ∈ Ioo (0:ℝ) (1/2))
    (hl : 11/24 ≤ α) :
    1 ≤ (2:ℝ)^(71*(n+3)) * mass α n (trials n) := by
  have hx := Central.transform_mem (show α ∈ Icc (11/24:ℝ) (1/2) from ⟨hl,ha.2.le⟩)
  have hi : 1-2*α ∈ Ico (0:ℝ) 1 := ⟨hx.1,by linarith [hx.2]⟩
  have hp := (Central.index_mode n hx).lower hi
  have he := pow_le_pow_left₀ (by norm_num) hp 2
  rw [one_pow,mul_pow] at he
  have hq : ((trials n:ℝ)+1)^2 ≤ (2:ℝ)^(4*(n+3)) := by
    have ht : ((trials n:ℝ)+1) ≤ (4:ℝ)^(n+3) := by exact_mod_cast Central.trial_bound n
    have hv := pow_le_pow_left₀ (by positivity) ht 2
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_mul,
      show 2*((n+3)*2) = 4*(n+3) by omega] at hv
    exact hv
  have hr := h.prob (trials_ge (Central.index_lt n hx).le) ha
  have hw := he.trans (mul_le_mul hq hr (by positivity) (by positivity))
  rw [← mul_assoc,← pow_add,show 4*(n+3)+67*(n+3) = 71*(n+3) by omega] at hw
  exact hw

end
end Theory.KitaevPauli.Ring.Boxes
