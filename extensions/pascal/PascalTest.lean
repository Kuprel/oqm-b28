import PascalOrder

/-!
# An integer obstruction to a second transition
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Pascal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

variable {d : ℕ}

def Test (d n : ℕ) : Prop :=
  let k := (n+3)^2
  ∀ i ≤ cutoff k, ∀ j ≤ cutoff k, i < j →
    d^k*(ways k i * allCount n k j) ≤ (d+1)^k*(allCount n k i * ways k j)

theorem Test.rule (h : Test d n) (hd : 0 < d) :
    let k := (n+3)^2
    Rule n k (cutoff k) ((((d:ℝ)+1)/d)^k) := by
  intro k i hi j hj hij
  have hv : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ ((d:ℝ)^k)]
  exact_mod_cast h i hi j hj hij

theorem Step.test (h : Step n ((n+3)^2) (cutoff ((n+3)^2))) (d : ℕ) : Test d n := by
  let k := (n+3)^2
  intro i hi j hj hij
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : d ≤ d+1) k)
    (h.ordered (cutoff_le k) hij.le hj)

theorem failure (ha : 23/50 < α) (hab : α < β) (hb : β < 1/2)
    (he : densityE α = 0) (hf : 0 < densityE β) :
    ∃ m : ℕ, ∀ d ≥ m, ∀ n ≥ m, ¬ Test d n := by
  obtain ⟨D,hD⟩ := exists_nat_gt (1/densityE β)
  have hp : 0 < (D:ℝ) := (by positivity : (0:ℝ) < 1/densityE β).trans hD
  have hq : 0 < D := by exact_mod_cast hp
  have h₁ : 1 ≤ ((D:ℝ)+1)/D := by rw [le_div_iff₀ hp]; linarith
  have h₂ : (((D:ℝ)+1)/D)*(1-densityE β) < 1 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hp]
    linarith only [(div_lt_iff₀ hf).mp hD,hf]
  obtain ⟨m,hm⟩ := increase ha hab hb he hf h₁ h₂
  refine ⟨max m D,fun d hd n hn ht => hm n (by omega) ?_⟩
  have hv : (D:ℝ) ≤ d := by exact_mod_cast (show D ≤ d by omega)
  have hw : ((d:ℝ)+1)/d ≤ ((D:ℝ)+1)/D := by
    rw [div_le_div_iff₀ (hp.trans_le hv) hp]
    linarith only [hv]
  intro i hi j hj hij
  apply (ht.rule (by omega) i hi j hj hij).trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw _) (by positivity)

theorem obstruction (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p)
    (hl : 23/50 < p) (h : ¬ ∀ a ∈ Icc p (1/2:ℝ), densityE a = 0) :
    ∃ m : ℕ, ∀ d ≥ m, ∀ n ≥ m, ¬ Test d n := by
  push Not at h
  obtain ⟨a,ha,hn⟩ := h
  have ha0 : p < a := ha.1.lt_of_ne (fun he => hn (he ▸ hp.1.2))
  have ha1 : a < 1/2 := ha.2.lt_of_ne (fun he => hn (he.symm ▸ density_half))
  have h0 : 0 ≤ a := by linarith
  exact failure hl ha0 ha1 hp.1.2 ((density_nonneg ⟨h0,ha.2⟩).lt_of_ne (Ne.symm hn))

theorem single_of_test (h : ∀ m : ℕ, ∃ d ≥ m, ∃ n ≥ m, Test d n)
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p)
    (hl : 23/50 < p) : ∀ a ∈ Icc p (1/2:ℝ), densityE a = 0 := by
  by_contra hn
  obtain ⟨m,hm⟩ := obstruction hp hl hn
  obtain ⟨d,hd,n,hN,ht⟩ := h m
  exact hm d hd n hN ht

theorem single_of_concave (h : ∀ m : ℕ, ∃ n ≥ m, Concave n ((n+3)^2) (cutoff ((n+3)^2)))
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p)
    (hl : 23/50 < p) : ∀ a ∈ Icc p (1/2:ℝ), densityE a = 0 := by
  refine single_of_test (fun m => ?_) hp hl
  obtain ⟨n,hn,hC⟩ := h m
  exact ⟨m,le_rfl,n,hn,(hC.step (cutoff_le _)).test m⟩

end
end Theory.KitaevPauli.Ring.Pascal
