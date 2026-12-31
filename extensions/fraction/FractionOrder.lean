import FractionLimit

/-!
# One ordered row suffices for monotonicity of the normalized density
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevPauli.Ring.Fraction
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Terminal
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def uniformRows : Prop :=
  ∀ m : ℕ, ∃ n l : ℕ, m ≤ n+3 ∧ (n+3)*m < l ∧ Ordered n l

theorem fraction_le (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (hab : α < β) (h : Ordered n l) : fraction β n l ≤ fraction α n l :=
  mul_le_mul_of_nonneg_left (h.compare (parameter_pos hb).le (parameter_order ha hab))
    (div_nonneg (by positivity) (sites_pos n).le)

theorem tilted (h : uniformRows) :
    AntitoneOn (fun α => densityE α / weight α) (Ioo (0:ℝ) (1/2)) := by
  intro α ha β hb hab
  rcases hab.eq_or_lt with he|he
  · rw [he]
  change densityE β / weight β ≤ densityE α / weight α
  rw [div_le_div_iff₀ (weight_pos hb) (weight_pos ha)]
  by_contra! ht
  let D := densityE β * weight α - densityE α * weight β
  have hd : 0 < D := sub_pos.mpr ht
  obtain ⟨m,hm⟩ := exists_nat_gt ((9*weight α+9*weight β)/(2*D))
  have h0 : (0:ℝ) < m := lt_trans (by
    have pa := weight_pos ha
    have pb := weight_pos hb
    positivity) hm
  have ml : 0 < m := by exact_mod_cast h0
  obtain ⟨n,l,hn,hl,ho⟩ := h m
  have hu := (abs_le.mp (accuracy ha ml hn hl)).2
  have hv := (abs_le.mp (accuracy hb ml hn hl)).1
  have f := fraction_le ha hb he ho
  have hg := (div_lt_iff₀ (by positivity : 0 < 2*D)).mp hm
  unfold D at hg
  linarith only [hg,mul_le_mul_of_nonneg_left hu (weight_pos hb).le,
    mul_le_mul_of_nonneg_left hv (weight_pos ha).le,
    mul_le_mul_of_nonneg_left f (mul_nonneg h0.le (mul_nonneg (weight_pos ha).le (weight_pos hb).le))]

theorem density (h : uniformRows) : AntitoneOn densityE (Ioo (0:ℝ) (1/2)) := by
  intro α ha β hb hab
  have hw : weight β ≤ weight α := by
    unfold weight
    exact pow_le_pow_left₀ (by linarith [hb.2]) (by linarith) _
  have ht := (div_le_div_iff₀ (weight_pos hb) (weight_pos ha)).mp (tilted h ha hb hab)
  exact le_of_mul_le_mul_right
    (ht.trans (mul_le_mul_of_nonneg_left hw (density_nonneg (Ioo_subset_Icc_self ha)))) (weight_pos ha)

end
end Theory.KitaevPauli.Ring.Fraction
