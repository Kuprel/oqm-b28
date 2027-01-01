import WordFractionSplit

/-! The part retaining the symmetry carries a fixed fraction of every unsigned pairing. -/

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

theorem take_gate (hn : 1 ≤ n) (h : Ready M) (p : Both u) (e : M u = u) :
    ∃ x, Part M x (idle n *ᵥ u) (rate n) := by
  obtain ⟨i,hi,eq⟩ := outside hn h.1 e
  let x := u+(4:ℝ) • ∑ j ∈ (Finset.range n).erase i, gate j u
  have ex : idle n *ᵥ u = x + (4:ℝ) • gate i u := by
    rw [idle_sum,← Finset.sum_erase_add _ _ hi,smul_add,← add_assoc]
  have px : Both x := plus p (mult (collect _ (fun j => (individual p j).1)) (by norm_num))
  refine ⟨x,?_,px,?_,?_⟩
  · unfold x
    rw [map_add,map_smul,e,eq]
  · rw [ex,add_sub_cancel_left]
    exact mult (individual p i).1 (by norm_num)
  · intro v hv
    have a : (2*(n:ℝ)-1)*(u ⬝ᵥ v) ≤ x ⬝ᵥ v := gate_floor p hv hi
    have b := dot_gate p hv i
    have g : 0 ≤ 2*(n:ℝ)-1 := by
      have k : (1:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [ex,add_dotProduct,smul_dotProduct,smul_eq_mul,rate,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    linarith only [a,mul_le_mul_of_nonneg_left b g]

theorem take_bonus (hn : 3 ≤ n) (h : Ready M) (p : Both u) (e : M u = u) :
    ∃ x, Part M x (move n *ᵥ u) (rate n) := by
  obtain ⟨i,hi,eq⟩ := outside (by omega : 1 ≤ n) h.2 e
  let x := ∑ j ∈ (Finset.range n).erase i, bonus j u
  have ex : move n *ᵥ u = x + bonus i u := by
    rw [move_sum,← Finset.sum_erase_add _ _ hi]
  refine ⟨x,eq,collect _ (fun j => (individual p j).2),?_,?_⟩
  · rw [ex,add_sub_cancel_left]
    exact (individual p i).2
  · intro v hv
    have a : ((n:ℝ)-1)*(u ⬝ᵥ v) ≤ x ⬝ᵥ v := bonus_floor p hv hi
    have b := dot_bonus p hv i
    have k : (3:ℝ) ≤ n := by exact_mod_cast hn
    have g : 0 ≤ 2*(n:ℝ)-1 := by linarith
    rw [ex,add_dotProduct,rate,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [a,mul_le_mul_of_nonneg_left b g,
      mul_nonneg (show 0 ≤ 2*(n:ℝ)-5 by linarith) (p.1.dot hv.1)]

theorem one_step (hn : 3 ≤ n) (h : Ready M) (p : Both u) (e : M u = u) (b : Bool) :
    ∃ x, Part M x (letter n b *ᵥ u) (rate n) := by
  cases b
  · exact take_gate (by omega) h p e
  · exact take_bonus hn h p e

end
end Theory.KitaevCut.WordFraction
