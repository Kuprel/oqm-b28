import PrefixWitness

/-!
# A single scalar comparison after optimizing all weights
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Prefix
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def center (t : ℝ) (u : Vec n) :=
  ∑ i ∈ range (n+1), mean t u i * bond t u i / level t u i

def mass (t : ℝ) (u : Vec n) :=
  ∑ i ∈ range (n+1), (mean t u i)^2 / level t u i

def loss (t : ℝ) (u : Vec n) :=
  ∑ i ∈ range (n+1), (1 - (bond t u i)^2 / level t u i)

variable {u : Vec n}

theorem level_pos (ht : 0 < t) (hu : Good (D t n) u 0) (hi : i ≤ n) :
    0 < level t u i :=
  (sq_pos_of_pos (ht.trans_le (bond_range ht hu hi).1)).trans_le (level_lower hu i)

theorem loss_nonneg (ht : 0 < t) (hu : Good (D t n) u 0) : 0 ≤ loss t u := by
  refine sum_nonneg fun i hi => sub_nonneg.mpr ?_
  exact (div_le_one (level_pos ht hu (Nat.le_of_lt_succ (mem_range.mp hi)))).mpr
    (level_lower hu i)

theorem optimal (ht : 0 < t) (hu : Good (D t n) u 0) (hi : i ≤ n) (h : ℝ) :
    weight t u i h ((mean t u i + h*bond t u i)/level t u i) =
      (mean t u i)^2/level t u i + 2*h*(mean t u i*bond t u i/level t u i)
        + h^2 - h^2*(1-(bond t u i)^2/level t u i) := by
  have hp := (level_pos ht hu hi).ne'
  unfold weight
  field_simp
  ring

theorem quadratic (ht : 0 < t) (hu : Good (D t n) u 0) (h : ℝ) :
    2*h*(center t u - u ⬝ᵥ (direction n *ᵥ u)) ≤ 1 - mass t u + h^2*loss t u := by
  have hb := bound ht hu h (fun i => (mean t u i + h*bond t u i)/level t u i)
  rw [sum_congr (rfl : range (n+1) = _) fun i hi =>
    optimal ht hu (Nat.le_of_lt_succ (mem_range.mp hi)) h] at hb
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at hb
  unfold center mass loss
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  linarith only [hb]

theorem mass_le (ht : 0 < t) (hu : Good (D t n) u 0) : mass t u ≤ 1 := by
  linarith only [quadratic ht hu 0]

theorem quadratic_le (h0 : 0 ≤ c) (h : ∀ x : ℝ, 2*x*a ≤ b+x^2*c) :
    a^2 ≤ b*c := by
  rcases h0.eq_or_lt with h0|h0
  · subst c
    by_cases ha : a = 0
    · simp [ha]
    have hh := h ((b+1)/(2*a))
    have eq : 2*((b+1)/(2*a))*a = b+1 := by field_simp
    rw [eq,mul_zero,add_zero] at hh
    linarith only [hh]
  · have hh := h (a/c)
    field_simp at hh
    linarith only [hh]

theorem deviation (ht : 0 < t) (hu : Good (D t n) u 0) :
    (center t u - u ⬝ᵥ (direction n *ᵥ u))^2 ≤ (1 - mass t u)*loss t u :=
  quadratic_le (loss_nonneg ht hu) (quadratic ht hu)

theorem positive_of_center (ht : 0 < t) (hu : Good (D t n) u 0)
    (hc : 0 < center t u) (hd : (1 - mass t u)*loss t u < (center t u)^2) :
    0 < u ⬝ᵥ (direction n *ᵥ u) := by
  by_contra! hn
  exact (hd.trans_le (pow_le_pow_left₀ hc.le (show center t u ≤ center t u - u ⬝ᵥ (direction n *ᵥ u) by linarith only [hn]) 2)).not_ge (deviation ht hu)

theorem single_of_center
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (test : ∀ M : ℕ, ∃ n ≥ M, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
      ∀ u, Good (D t n) u 0 → 0 < center t u ∧
        (1 - mass t u)*loss t u < (center t u)^2) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_root_direction hp
  intro M
  obtain ⟨n,hM,hn⟩ := test M
  refine ⟨n,hM,?_⟩
  intro t ht u hu
  obtain ⟨hc,hd⟩ := hn t ht u hu
  exact positive_of_center (lt_trans (firstRoot_least n).1.1 ht.1) hu hc hd

end
end Theory.KitaevCut.Prefix
