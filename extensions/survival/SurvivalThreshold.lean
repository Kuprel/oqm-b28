import SurvivalWindow

/-!
# Detecting zero density with one explicit polynomial per size

A failure gives positive density. A pass along any unbounded
subsequence gives zero density.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Theory.KitaevPauli.Ring.Survival
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k : ℕ} {a b r s t c d p K x y α β : ℝ}

open Polynomial

theorem zero_of_often (ha : α ∈ Ioo (0:ℝ) (1/2))
    (h : ∀ m : ℕ, ∃ n ≥ m, Pass α n) : densityE α = 0 := by
  have hc := Ioo_subset_Icc_self ha
  by_contra hn
  have hd := lt_of_le_of_ne (density_nonneg hc) (Ne.symm hn)
  obtain ⟨m,hm⟩ := exists_nat_gt (17/densityE α)
  obtain ⟨n,hmn,ht⟩ := h m
  have hle : (m:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast hmn.trans (by omega : n ≤ n+3)
  have hi := (div_lt_iff₀ hd).mp (hm.trans_le hle)
  linarith only [hi, (abs_le.mp (KitaevLimit.ring_error hc n)).1, pass_bound ha ht]

theorem zero_iff_often (ha : α ∈ Ioo (0:ℝ) (1/2)) :
    densityE α = 0 ↔ ∀ m : ℕ, ∃ n ≥ m, Pass α n :=
  ⟨fun h m => ⟨m,le_rfl,pass_of_zero ha h m⟩,zero_of_often ha⟩

theorem zero_iff_all (ha : α ∈ Ioo (0:ℝ) (1/2)) : densityE α = 0 ↔ ∀ n, Pass α n :=
  ⟨pass_of_zero ha,fun h => zero_of_often ha fun m => ⟨m,le_rfl,h m⟩⟩

def threshold (n : ℕ) : ℝ[X] :=
  C ((8:ℝ)^(n+3)) * realPoly n ((n+3)^2) -
  C (((n+3:ℕ):ℝ)^((n+3)^2)) * (1+X)^(2*(n+3)^2)

theorem threshold_iff (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    0 ≤ eval (parameter α) (threshold n) ↔ Pass α n := by
  rw [threshold,eval_sub,eval_mul,eval_mul,eval_C,eval_C,eval_pow,eval_add,eval_one,eval_X,
    sub_nonneg,Pass,normalized,div_pow,one_pow,div_div]
  have hp := parameter_pos ha
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  ring_nf

theorem zero_iff_threshold (ha : α ∈ Ioo (0:ℝ) (1/2)) :
    densityE α = 0 ↔ ∀ n, 0 ≤ eval (parameter α) (threshold n) := by
  rw [zero_iff_all ha]
  exact forall_congr' fun n => (threshold_iff ha n).symm

theorem positive_of_failure (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ)
    (hf : eval (parameter α) (threshold n) < 0) : 0 < densityE α := by
  apply lt_of_le_of_ne (density_nonneg (Ioo_subset_Icc_self ha))
  exact fun e => hf.not_ge ((zero_iff_threshold ha).mp e.symm n)

theorem single_of_pass
    (h : ∀ m : ℕ, ∃ n ≥ m, ∀ s t : ℝ, 0 < s → s < t →
      0 ≤ eval t (threshold n) → 0 ≤ eval s (threshold n))
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  intro a ha
  rcases ha.2.eq_or_lt with rfl|he
  · exact density_half
  rcases ha.1.eq_or_lt with rfl|hlt
  · exact hp.1.2
  have ha' : a ∈ Ioo (0:ℝ) (1/2) := ⟨hpos.trans hlt,he⟩
  have hp' : p ∈ Ioo (0:ℝ) (1/2) := ⟨hpos,hlt.trans he⟩
  apply zero_of_often ha'
  intro m
  obtain ⟨n,hn,ht⟩ := h m
  refine ⟨n,hn,(threshold_iff ha' n).mp ?_⟩
  have h0 := (zero_iff_threshold hp').mp hp.1.2 n
  rcases (parameter_order hp' hlt).eq_or_lt with eq|lt
  · rwa [eq]
  exact ht _ _ (parameter_pos ha') lt h0

end
end Theory.KitaevPauli.Ring.Survival
