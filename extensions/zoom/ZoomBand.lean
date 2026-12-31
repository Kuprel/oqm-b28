import ShadeSearch

/-!
# A pair of opposite signs inside a prescribed band of exponents
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Zoom
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def Clash (n k : ℕ) (a b : ℝ) : Prop :=
  ∃ i j, i < j ∧ j ≤ 2*k+1 ∧ a * (2*k:ℕ) ≤ (i:ℝ) ∧ (j:ℝ) ≤ b * (2*k:ℕ) ∧
    rightCount n k i < leftCount n k i ∧ leftCount n k j < rightCount n k j

def Cut (n k m : ℕ) (a b : ℝ) : Prop :=
  (∀ i < m, i ≤ 2*k+1 → a * (2*k:ℕ) ≤ (i:ℝ) → balance n k i ≤ 0) ∧
  (∀ i ≥ m, i ≤ 2*k+1 → (i:ℝ) ≤ b * (2*k:ℕ) → 0 ≤ balance n k i)

theorem cut (h : ¬ Clash n k a b) : ∃ m, Cut n k m a b := by
  classical
  let E (i : ℕ) := i ≤ 2*k+1 ∧ a * (2*k:ℕ) ≤ (i:ℝ) ∧ rightCount n k i < leftCount n k i
  by_cases he : ∃ i, E i
  · have hm := Nat.find_spec he
    refine ⟨Nat.find he,?_,?_⟩
    · intro i hi hu hl
      by_contra! hg
      apply Nat.find_min he hi
      exact ⟨hu,hl,by exact_mod_cast sub_pos.mp hg⟩
    · intro i hi hu hr
      by_contra! hg
      have hh : leftCount n k i < rightCount n k i := by exact_mod_cast sub_neg.mp hg
      have hn : Nat.find he ≠ i := by rintro rfl;exact hh.not_ge hm.2.2.le
      exact h ⟨_,_,hi.lt_of_ne hn,hu,hm.2.1,hr,hm.2.2,hh⟩
  refine ⟨2*k+2,?_,by intros;omega⟩
  intro i _ hu hl
  by_contra! hg
  exact he ⟨i,hu,hl,by exact_mod_cast sub_pos.mp hg⟩

theorem Clash.spike (h : Clash n k a b) :
    ∃ i : ℕ, a * (2*k:ℕ) ≤ (i:ℝ)+1 ∧ (i:ℝ)+2 ≤ b * (2*k:ℕ) ∧
      Spike n k i ∧ Increase n k i := by
  obtain ⟨i,j,hij,_,ha,hb,hi,hj⟩ := h
  obtain _|i := i
  · simp [leftCount] at hi
  obtain _|j := j
  · omega
  simp only [leftCount,rightCount,Polynomial.coeff_X_mul] at hi hj
  obtain ⟨l,hl,hu,hg⟩ := between (show i < j by omega) hi.le hj
  refine ⟨l,ha.trans ?_,le_trans ?_ hb,hg,hg.ratio⟩
  · exact_mod_cast (show i+1 ≤ l+1 by omega)
  · exact_mod_cast (show l+2 ≤ j+1 by omega)

end
end Theory.KitaevCut.Zoom
