import CutTestLoad

/-!
# The two smallest signed cuts
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

set_option exponentiation.threshold 512

def Simple (n : ℕ) : Prop :=
  (∃! t : ℝ, 0 < t ∧ (D t n).det = 0) ∧
  ∀ t : ℝ, 0 < t → (D t n).det = 0 → ∀ u, Good (D t n) u 0 →
    0 < u ⬝ᵥ (direction n *ᵥ u)

theorem Enclosed.simple (hc : Enclosed n p h) : Simple n := ⟨hc.1,hc.2.2⟩

theorem initial_base (hn : n ≤ 1) : D 0 n = -1 := by
  interval_cases n
  · simp [D]
  · change (fromBlocks (D 0 0) ((1*(0:ℝ)) • 1) ((1*(0:ℝ)) • 1)
      (-D 0 0 - (2:ℝ) • T 0) : Matrix (Cube 0 ⊕ Cube 0) (Cube 0 ⊕ Cube 0) ℝ) = -1
    ext (i|i) (j|j) <;> simp [D,T,Matrix.one_apply]
    split <;> norm_num

theorem initial_pair {u v : Cube n → ℝ} {t r : ℝ} (hn : n ≤ 1) (ht : 0 < t)
    (hr : 0 < r) (hu : Good (D t n) u 0) (hv : Good (D r n) v 0) :
    0 < u ⬝ᵥ (direction n *ᵥ v) := by
  have h₁ := hu.pos (site ht n).neg (site ht n).conn
  have h₂ := hv.pos (site hr n).neg (site hr n).conn
  have h₃ : 0 < u ⬝ᵥ v := Finset.sum_pos (fun i _ => mul_pos (h₁ i) (h₂ i)) univ_nonempty
  have h₄ := pairing ht hu 0 v
  rw [initial_base hn,neg_mulVec,one_mulVec,dotProduct_neg,sub_zero] at h₄
  exact pos_of_mul_pos_right (by linarith : 0 < t * (u ⬝ᵥ (direction n *ᵥ v))) ht.le

theorem initial (hn : n ≤ 1) : Simple n := by
  refine ⟨?_,fun t ht _ u hu => initial_pair hn ht ht hu hu⟩
  obtain ⟨hs,hrs⟩ := (firstRoot_least n).1
  obtain ⟨v,hv⟩ := root_witness hs hrs
  refine ⟨firstRoot n,⟨hs,hrs⟩,?_⟩
  rintro t ⟨ht,hrt⟩
  obtain ⟨u,hu⟩ := root_witness ht hrt
  exact same_root ht hu hv (initial_pair hn ht hs hu hv)


end
end Theory.KitaevCut.CutBits
