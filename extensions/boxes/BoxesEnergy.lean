import BoxesMass

/-!
# A balanced count criterion for zero energy density
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Boxes
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open PathGap Real

theorem log_double (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    log (mass α n (trials n)) ≤ ((n+3:ℕ):ℝ) * (log 2 - 4*ringE α n) := by
  have h : root α n ≤ exp (root α n - 1) := by
    simpa only [sub_add_cancel] using add_one_le_exp (root α n-1)
  have he := (mass_bounds ha n (trials n)).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (root_nonneg ha n) h _) (by positivity))
  have hl := log_le_log (mass_pos' ha _ _) he
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_exp,trials,steps,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,root] at hl
  apply hl.trans
  apply le_of_eq
  field_simp
  ring

theorem Pass.bound (h : Pass n (Central.index n α)) (ha : α ∈ Icc (11/24:ℝ) (1/2)) :
    ((n+3:ℕ):ℝ)*densityE α < 13 := by
  rcases ha.2.eq_or_lt with he|hr
  · rw [he,density_half,mul_zero]
    norm_num
  have hg : α ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith [ha.1],hr⟩
  have hm := log_le_log (by norm_num) (h.mass_lower hg ha.1)
  rw [log_one,log_mul (by positivity) (mass_pos' hg _ _).ne',log_pow,
    Nat.cast_mul,Nat.cast_ofNat] at hm
  have hl := log_double hg n
  have hw : 4*ringE α n ≤ 72*log 2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((n+3:ℕ):ℝ) by positivity)
    linarith only [hm,hl]
  have he := (abs_le.mp (Theory.KitaevBlock.Tilt.quarter n (Ioo_subset_Icc_self hg))).1
  linarith only [he,hw,log_two_lt_d9]

theorem pass_iff (ha : α ∈ Icc (11/24:ℝ) (1/2)) :
    densityE α = 0 ↔ ∀ m : ℕ, ∃ n ≥ m, Pass n (Central.index n α) := by
  refine ⟨fun h m => ⟨m,le_rfl,pass_of_zero ha h m⟩,fun h => ?_⟩
  apply le_antisymm _ (density_nonneg ⟨by linarith [ha.1],ha.2⟩)
  by_contra! hp
  obtain ⟨m,hm⟩ := exists_nat_gt (13/densityE α)
  obtain ⟨n,hn,ht⟩ := h m
  have he : (m:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (show m ≤ n+3 by omega)
  exact (ht.bound ha).not_ge ((div_lt_iff₀ hp).mp (hm.trans_le he)).le

theorem positive_iff (ha : α ∈ Icc (11/24:ℝ) (1/2)) :
    0 < densityE α ↔ ∃ n : ℕ, reference n (Central.index n α) ^ 2 >
      2^(67*(n+3)) * entry n (trials n) (Central.index n α) (Central.index n α) := by
  have hz : densityE α = 0 ↔ ∀ n : ℕ, Pass n (Central.index n α) :=
    ⟨fun h => pass_of_zero ha h,fun h => (pass_iff ha).mpr fun m => ⟨m,le_rfl,h m⟩⟩
  have h0 : 0 ≤ densityE α := density_nonneg ⟨by linarith [ha.1],ha.2⟩
  rw [lt_iff_le_and_ne,and_iff_right h0,ne_comm,Ne,hz,not_forall]
  exact exists_congr fun n => not_le

end
end Theory.KitaevPauli.Ring.Boxes
