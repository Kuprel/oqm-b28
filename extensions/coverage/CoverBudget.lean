import CoverLift

/-!
# Comparing a set of moves with the identity on the cone
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cover
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band Moving Odds
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

/-- A bilinear lower estimate formed from entrywise and Fourier positivity. -/
def Lower (A : Mat n) := ∃ B : Mat n, Preserves B ∧ ∀ i j, B i j ≤ A i j

variable {A B : Mat n} {u v : Vec n}

theorem Lower.dot (ha : Lower A) (hu : Cone u) (hv : Cone v) :
    0 ≤ u ⬝ᵥ (A *ᵥ v) := by
  obtain ⟨B,hb,hm⟩ := ha
  refine (hu.2.dot (hb v hv.2)).trans ?_
  apply Finset.sum_le_sum
  intro i _
  refine mul_le_mul_of_nonneg_left ?_ (hu.1 i)
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hm i j) (hv.1 j)

theorem Lower.plus (ha : Lower A) (hb : Lower B) : Lower (A+B) := by
  obtain ⟨C,hc,he⟩ := ha
  obtain ⟨D,hd,hf⟩ := hb
  refine ⟨C+D,?_,fun i j => add_le_add (he i j) (hf i j)⟩
  intro v hv
  rw [add_mulVec]
  exact (hc _ hv).add (hd _ hv)

theorem Lower.up (ha : Lower A) : Lower (twin A) := by
  obtain ⟨C,hc,he⟩ := ha
  refine ⟨twin C,hc.up,?_⟩
  intro i j
  cases i <;> cases j
  · exact he _ _
  · exact le_rfl
  · exact le_rfl
  · exact he _ _

theorem lo_zero (n : ℕ) : Lower (0 : Mat n) :=
  ⟨0,(allowed_zero n).stable,fun _ _ => le_rfl⟩

structure Budget (A : Mat n) (w : ℝ) : Prop where
  ok : Allowed A
  small : Lower (A - (2*w) • (1 : Mat n))
  large : Lower ((8*w) • (1 : Mat n) - A)

theorem Budget.up (ha : Budget A w) : Budget (twin A) w := by
  refine ⟨ha.ok.up,?_,?_⟩
  · have h := ha.small.up
    rwa [twin_sub,twin_smul,twin_one] at h
  · have h := ha.large.up
    rwa [twin_sub,twin_smul,twin_one] at h

theorem Budget.plus (ha : Budget A w) (hb : Budget B z) : Budget (A+B) (w+z) := by
  refine ⟨ha.ok.plus hb.ok,?_,?_⟩
  · rw [mul_add,add_smul,← sub_add_sub_comm]
    exact ha.small.plus hb.small
  · rw [mul_add,add_smul,← sub_add_sub_comm]
    exact ha.large.plus hb.large

theorem budget_zero (n : ℕ) : Budget (0 : Mat n) 0 := by
  refine ⟨allowed_zero n,?_,?_⟩ <;> simpa using lo_zero n

theorem Budget.low (ha : Budget A w) (hu : Cone u) (hv : Cone v) :
    2*w*(u ⬝ᵥ v) ≤ u ⬝ᵥ (A *ᵥ v) := by
  have h := ha.small.dot hu hv
  rwa [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    sub_nonneg] at h

theorem Budget.high (ha : Budget A w) (hu : Cone u) (hv : Cone v) :
    u ⬝ᵥ (A *ᵥ v) ≤ 8*w*(u ⬝ᵥ v) := by
  have h := ha.large.dot hu hv
  rwa [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    sub_nonneg] at h

end
end Theory.KitaevCut.Cover
