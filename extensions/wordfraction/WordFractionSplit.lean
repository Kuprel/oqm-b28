import WordFractionCone

/-! Remove a single summand to keep a prescribed symmetry. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WordFraction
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

open WordLength
variable {M : Action n} {v₁ v₂ v₃ v₄ : V n}

def rate (n : ℕ) : ℝ := (2*(n:ℝ)-1)/(2*n+7)

theorem rate_nonneg (hn : 1 ≤ n) : 0 ≤ rate n := by
  unfold rate
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact div_nonneg (by linarith) (by positivity)

theorem rate_le (n : ℕ) : rate n ≤ 1 := by
  rw [rate,div_le_iff₀ (by positivity)]
  linarith

def Part (M : Action n) (x y : V n) (s : ℝ) :=
  M x = x ∧ Both x ∧ Both (y-x) ∧ ∀ v, Both v → s * (y ⬝ᵥ v) ≤ x ⬝ᵥ v

theorem outside {g : ℕ → V n → V n} (hn : 1 ≤ n) (h : Loss M g) (e : M u = u) :
    ∃ d ∈ Finset.range n,
      M (∑ i ∈ (Finset.range n).erase d, g i u) =
        ∑ i ∈ (Finset.range n).erase d, g i u := by
  obtain ⟨d,hd⟩ := h.1
  let k := if d < n then d else 0
  have hk : k < n := by unfold k; split <;> omega
  refine ⟨k,Finset.mem_range.mpr hk,?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have h₁ := Finset.mem_erase.mp hi
  have h₂ := Finset.mem_range.mp h₁.2
  have h₃ : i ≠ d := by
    intro eq
    apply h₁.1
    unfold k
    simp [← eq,h₂]
  rw [← hd i h₃,e]

theorem gate_floor (h : Both u) (k : Both v) (hd : i ∈ Finset.range n) :
    (2*(n:ℝ)-1) * (u ⬝ᵥ v) ≤
      (u + (4:ℝ) • ∑ j ∈ (Finset.range n).erase i, gate j u) ⬝ᵥ v := by
  have a := sum_le_sum (s := (Finset.range n).erase i) (fun j _ => gate_lower h k j)
  have hi : 1 ≤ n := by have := mem_range.mp hd;omega
  rw [← Finset.mul_sum,Finset.sum_const,Finset.card_erase_of_mem hd,Finset.card_range,
    nsmul_eq_mul,Nat.cast_sub hi,Nat.cast_one] at a
  rw [add_dotProduct,smul_dotProduct,smul_eq_mul,sum_dotProduct]
  linarith only [a]

theorem bonus_floor (h : Both u) (k : Both v) (hd : i ∈ Finset.range n) :
    ((n:ℝ)-1) * (u ⬝ᵥ v) ≤
      (∑ j ∈ (Finset.range n).erase i, bonus j u) ⬝ᵥ v := by
  have a := sum_le_sum (s := (Finset.range n).erase i) (fun j _ => bonus_lower h k j)
  have hi : 1 ≤ n := by have := mem_range.mp hd;omega
  rw [Finset.sum_const,Finset.card_erase_of_mem hd,Finset.card_range,nsmul_eq_mul,
    Nat.cast_sub hi,Nat.cast_one] at a
  rw [sum_dotProduct]
  exact a

end
end Theory.KitaevCut.WordFraction
