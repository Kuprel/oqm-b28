import WordLengthFlip

/-! At most one bit per letter can incur a loss. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WordLength
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open AnchorPower

open PowerWords
variable {a₁ a₂ : ℝ} {p₁ p₂ : Cube n}

abbrev Action (n : ℕ) := V n →ₗ[ℝ] V n

def Loss (M : Action n) (g : ℕ → V n → V n) :=
  (∃ d, ∀ j, j ≠ d → ∀ x, g j (M x) = M (g j x)) ∧
    ∀ {u v w : V n}, Both u → P0 w → Cover v w →
    ∀ j, (g j (M u) - M (g j u)) ⬝ᵥ w ≤ 2 * (u ⬝ᵥ v)

def Ready (M : Action n) := Loss M gate ∧ Loss M bonus

theorem marked (hi : i ≤ n) : Ready (mark n i) :=
  ⟨⟨⟨i-2,fun _ e => sign_gate_eq hi (by omega)⟩,fun h p k => sign_gate_loss h p k i⟩,
   ⟨⟨i-1,fun _ e => sign_bonus_eq hi (by omega)⟩,fun h p k => sign_bonus_loss h p k i⟩⟩

theorem pushed (n i : ℕ) : Ready (push n i) :=
  ⟨⟨⟨i,fun _ e => push_gate_eq e⟩,fun h p k => push_gate_loss h p k i⟩,
   ⟨⟨i,fun _ e => push_bonus_eq e⟩,fun h p k => push_bonus_loss h p k i⟩⟩

variable {M : Action n} {g : ℕ → V n → V n}

theorem Loss.total (h : Loss M g) (hu : Both u) (hv : Both v) (hw : P0 w) (hc : Cover v w) :
    ((∑ i ∈ Finset.range n, g i (M u)) - M (∑ i ∈ Finset.range n, g i u)) ⬝ᵥ w ≤
      2 * (u ⬝ᵥ v) := by
  obtain ⟨⟨d,hd⟩,hz⟩ := h
  rw [map_sum,← Finset.sum_sub_distrib,sum_dotProduct]
  by_cases hdn : d ∈ Finset.range n
  · rw [Finset.sum_eq_single_of_mem d hdn (fun j _ h => by
      rw [hd j h,sub_self,zero_dotProduct])]
    exact hz hu hw hc d
  · rw [Finset.sum_eq_zero (fun j hj => by
      rw [hd j (by rintro rfl;contradiction),sub_self,zero_dotProduct])]
    exact mul_nonneg (by norm_num) (hu.1.dot hv.1)

theorem idle_budget (h : Ready M) (hu : Both u) (hv : Both v) (hw : P0 w) (hc : Cover v w) :
    (idle n *ᵥ M u - M (idle n *ᵥ u)) ⬝ᵥ w ≤ 8 * (u ⬝ᵥ v) := by
  have hg := h.1.total hu hv hw hc
  rw [idle_sum,idle_sum,map_add,map_smul,add_sub_add_left_eq_sub,← smul_sub,
    smul_dotProduct,smul_eq_mul]
  linarith only [hg]

theorem move_budget (h : Ready M) (hu : Both u) (hv : Both v) (hw : P0 w) (hc : Cover v w) :
    (move n *ᵥ M u - M (move n *ᵥ u)) ⬝ᵥ w ≤ 2 * (u ⬝ᵥ v) := by
  rw [move_sum,move_sum]
  exact h.2.total hu hv hw hc

end
end Theory.KitaevCut.WordLength
