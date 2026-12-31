import PascalStrict

/-!
# Log-concavity and adjacent ratios as sufficient tests
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Pascal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

def Step (n k m : ℕ) : Prop := ∀ j < m,
  (j+1) * allCount n k (j+1) ≤ (k+j) * allCount n k j

def Concave (n k m : ℕ) : Prop := ∀ j : ℕ, j+2 ≤ m →
  (j+2)*(k+j) * allCount n k j * allCount n k (j+2) ≤
    (j+1)*(k+j+1) * allCount n k (j+1)^2

theorem Concave.step (h : Concave n k m) (hm : m ≤ k) : Step n k m := by
  intro j hj
  induction j with
  | zero => simp [one_reset]
  | succ j ih =>
    have hi := ih (by omega)
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega : 0 < k+j) (count_pos n (by omega : j ≤ k)))
    calc
      _ = (j+2)*(k+j) * allCount n k j * allCount n k (j+2) := by ring
      _ ≤ _ := h j (by omega)
      _ = ((k+j+1)*allCount n k (j+1)) * ((j+1)*allCount n k (j+1)) := by ring
      _ ≤ ((k+j+1)*allCount n k (j+1)) * ((k+j)*allCount n k j) := Nat.mul_le_mul_left _ hi
      _ = _ := by ring

theorem Step.ordered (h : Step n k m) (hm : m ≤ k) (hij : i ≤ j) (hj : j ≤ m) :
    ways k i * allCount n k j ≤ allCount n k i * ways k j := by
  induction j,hij using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ j _ ih =>
    have he := ways_step (by omega : 0 < k) j
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < j+1)
    calc
      _ = ways k i * ((j+1)*allCount n k (j+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (h j hj)
      _ = (k+j) * (ways k i * allCount n k j) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (ih (by omega))
      _ = allCount n k i * ((k+j)*ways k j) := by ring
      _ = _ := by rw [← he]; ring

theorem Step.rule (h : Step n k m) (hm : m ≤ k) (hK : 1 ≤ K) :
    Rule n k m K := by
  intro i _ j hj hij
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hK)
  exact_mod_cast h.ordered hm hij.le hj

theorem initial (n k : ℕ) : Step n k 2 := by
  intro j hj
  interval_cases j
  · simp [one_reset]
  by_cases hk : k = 0
  · rw [hk,high n (by decide : 0 < 2)]
    exact Nat.zero_le _
  have h := Nat.mul_le_mul_left 2 (cap n k 2)
  have he := ways_step (Nat.pos_of_ne_zero hk) 1
  have hw : ways k 1 = k := by simp [ways]
  rw [one_reset,no_reset]
  refine h.trans ?_
  rw [mul_left_comm 2,he,hw]
  exact le_of_eq (by ring)

end
end Theory.KitaevPauli.Ring.Pascal
