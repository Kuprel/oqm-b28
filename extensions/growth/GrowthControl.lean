import GrowthOmissions

/-!
# Bounding every step from the sampled ratios
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Growth
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Probe Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

theorem next_sample (hi : 0 < i) (hj : i ≤ mark m j) :
    ∃ l, 0 < l ∧ l ≤ j ∧ i ≤ mark m l ∧ mark m l ≤ i + 216*m^3 := by
  induction j with
  | zero => simp [mark] at hj; omega
  | succ j ih =>
    rcases le_or_gt i (mark m j) with h|h
    · obtain ⟨l,hp,hl,ha,hb⟩ := ih h
      exact ⟨l,hp,by omega,ha,hb⟩
    · refine ⟨j+1,by omega,le_rfl,hj,?_⟩
      rw [mark,Nat.mul_succ]
      exact Nat.add_le_add_right h.le _

theorem Calm.all_steps (h : Calm m d) (hm : 0 < m) (hd : d ≤ m) (hi : 0 < i)
    (hu : i ≤ mark m (extent m)) :
    3*(d:ℝ)*excess (sizeIndex m) (steps (sizeIndex m)) i ≤ 4*steps (sizeIndex m) := by
  obtain ⟨l,hp,hl,ha,hb⟩ := next_sample hi hu
  have hc := small_mark hm (hl.trans (extent_le m))
  have ht := (quiet_iff _ _ (mark_pos hm hp) (by omega : mark m l ≤ steps (sizeIndex m))).mp
    (h l hp hl)
  have hg := mul_le_mul_of_nonneg_left (persists (sizeIndex m) ha
    (by omega : 4*mark m l ≤ steps (sizeIndex m))) (Nat.cast_nonneg (α := ℝ) d)
  have hw : 6*d*(mark m l-i) ≤ steps (sizeIndex m) := by
    rw [← span hm,show 6*mark m m = 6*m*(216*m^3) by unfold mark; ring]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hw' : 6*(d:ℝ)*((mark m l:ℝ)-i) ≤ steps (sizeIndex m) := by
    rw [← Nat.cast_sub ha]
    exact_mod_cast hw
  linarith only [ht,hg,hw']

theorem control_one (h : Calm m d) (hm : 0 < m) (hd : d ≤ m)
    (hx : 4 ≤ d*x) (hj : (steps (sizeIndex m):ℝ)*x ≤ j+1)
    (hu : j+1 ≤ mark m (extent m)) :
    3*(d:ℝ)*x*(height (sizeIndex m) (steps (sizeIndex m)) (j+1) -
      height (sizeIndex m) (steps (sizeIndex m)) j) ≤ 8 := by
  have ht := h.all_steps hm hd (by omega) hu
  have h1 : (0:ℝ) < 3*d*x := by linarith only [hx]
  have hg : 4/(3*(d:ℝ)*x) ≤ 1/2 := by rw [div_le_iff₀ h1]; linarith only [hx]
  have h2 : excess (sizeIndex m) (steps (sizeIndex m)) (j+1) ≤
      4/(3*(d:ℝ)*x)*(j+1) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h1]
    have hh : 0 < x := pos_of_mul_pos_right (by linarith only [hx] : 0 < (d:ℝ)*x)
      (by positivity)
    linarith only [hj,mul_le_mul_of_nonneg_right ht hh.le]
  have hb := small_mark hm (extent_le m)
  have hv := height_upper (sizeIndex m) (by omega : j < steps (sizeIndex m))
    (div_nonneg (by norm_num) h1.le) hg h2
  rw [mul_comm,← le_div_iff₀ h1]
  exact hv.trans_eq (by ring)

theorem control (h : Calm m d) (hm : 0 < m) (hd : d ≤ m)
    (hx : 4 ≤ d*x) (hi : (steps (sizeIndex m):ℝ)*x ≤ i)
    (ha : i ≤ j) (hu : j ≤ mark m (extent m)) :
    3*(d:ℝ)*x*(height (sizeIndex m) (steps (sizeIndex m)) j -
      height (sizeIndex m) (steps (sizeIndex m)) i) ≤ 8*((j:ℝ)-i) := by
  induction j,ha using Nat.le_induction with
  | base => simp
  | succ j ha ih =>
    have hb : (i:ℝ) ≤ j := by exact_mod_cast ha
    have ht := control_one h hm hd hx (by linarith only [hi,hb]) hu
    rw [Nat.cast_add_one]
    linarith only [ht,ih (by omega)]

end
end Theory.KitaevPauli.Ring.Growth
