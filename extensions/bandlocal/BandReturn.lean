import BandBlock

/-!
# Integer single transition tests allowing a separate dilation for each index
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Band
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
open Polynomial MeasureTheory
variable {x y w d g M θ : ℝ} {l : ℕ}

open Cluster

def Persistent (n k m i : ℕ) :=
  Relevant k i ∧ ∀ j : ℕ, 0 < j →
    (chosenSingle n (k*j)).coeff (i*j) +
      (m * Nat.log 2 (n+1)) * (bothStarts n (k*j)).coeff (i*j) <
    (chosenEmpty n (k*j)).coeff (i*j)

def Run (n k m B : ℕ) :=
  ∃ s w : ℕ, k ≤ B*w ∧ ∀ i, s ≤ i → i < s+w → Persistent n k m i

theorem persistent_iff (n k m i : ℕ) :
    Persistent n k m i ↔ Row n k (allowance m n) (98/1049) (7973/50000) i := by
  rw [Persistent,relevant_iff]
  rfl

theorem run_iff (n k m B : ℕ) :
    Run n k m B ↔ Block n k (allowance m n) B (98/1049) (7973/50000) := by
  simp only [Run,persistent_iff,Block]

theorem integer (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (m : ℕ) :
    ∀ᶠ n in atTop, ∃ B : ℕ, 0 < B ∧ ∀ᶠ k in atTop, Run n k m B := by
  obtain ⟨r,_,ha,hb,h⟩ := Band.necessary hp fail
  filter_upwards [h _ _ ha hb m] with n hn
  simpa only [run_iff] using blocks hn

theorem single (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (m : ℕ) (test : ∃ᶠ n in atTop, ∀ B : ℕ, 0 < B → ∃ᶠ k in atTop, ¬ Run n k m B) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra h
  obtain ⟨n,hn,B,hB,hb⟩ := (test.and_eventually (Band.integer hp h m)).exists
  obtain ⟨k,hk,he⟩ := ((hn B hB).and_eventually hb).exists
  exact hk he

def Pass (n k m i : ℕ) :=
  ∃ j : ℕ, 0 < j ∧ (chosenEmpty n (k*j)).coeff (i*j) ≤
    (chosenSingle n (k*j)).coeff (i*j) +
      (m * Nat.log 2 (n+1)) * (bothStarts n (k*j)).coeff (i*j)

theorem incompatible (h : Persistent n k m i) (hp : Pass n k m i) : False := by
  obtain ⟨j,hj,he⟩ := hp
  exact (h.2 j hj).not_ge he

theorem grid (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (m : ℕ) (test : ∃ᶠ n in atTop, ∃ᶠ k in atTop,
      ∀ i : ℕ, Relevant k i → Pass n k m i) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply Band.single hp m
  refine test.mono fun n hn _ _ => ?_
  refine (hn.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro k ⟨hk,hk'⟩ ⟨s,w,hs,hw⟩
  have h : 0 < w := Nat.pos_of_mul_pos_left (hk'.trans_le hs)
  have he := hw s le_rfl (Nat.lt_add_of_pos_right h)
  exact incompatible he (hk s he.1)

theorem local_test (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (test : ∀ q : ℝ, 98/1049 < q → q < 7973/50000 →
      ∃ a b : ℝ, a < q ∧ q < b ∧ ∃ m : ℕ, ∃ᶠ n in atTop,
        ∀ B : ℕ, 0 < B → ∃ᶠ k in atTop, ¬ Block n k (allowance m n) B a b) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra h
  obtain ⟨r,_,hl,hu,h⟩ := Band.necessary hp h
  obtain ⟨a,b,ha,hb,m,ht⟩ := test _ hl hu
  obtain ⟨n,hn,hf⟩ := (ht.and_eventually (h a b ha hb m)).exists
  obtain ⟨B,hB,he⟩ := blocks hf
  obtain ⟨k,hk,hb⟩ := ((hn B hB).and_eventually he).exists
  exact hk hb

end
end Theory.KitaevCut.Band
