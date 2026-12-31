import ShadeRatio

/-!
# Only a short initial segment needs adjacent comparisons
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Shade
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Polynomial

def Spike (n k i : ℕ) : Prop :=
  (crossed n k).coeff (i+1) ≤ (straight n k).coeff i ∧
  (straight n k).coeff (i+1) < (crossed n k).coeff (i+2)

def Increase (n k i : ℕ) : Prop :=
  (crossed n k).coeff (i+1) * (straight n k).coeff (i+1) <
    (crossed n k).coeff (i+2) * (straight n k).coeff i

theorem Spike.small (h : Spike n k i) : 5*i+7 < 6*k := by
  by_contra! he
  exact h.2.not_ge (high (by omega))

theorem earlier (h : 0 < (straight n k).coeff (i+1)) :
    0 < (straight n k).coeff i := by
  have e := successive n k i
  have f := (Nat.mul_pos (show 0 < 2*(i+1) by omega) h).trans_le
    ((Nat.le_add_right _ _).trans e)
  exact Nat.pos_of_mul_pos_left f

theorem Spike.ratio (h : Spike n k i) : Increase n k i := by
  have ht := h.2.trans_le (le_straight n k (i+2))
  have hp := earlier (i:=i) (earlier ((Nat.zero_le _).trans_lt ht))
  have e := Nat.mul_lt_mul_of_pos_right h.2 hp
  rw [mul_comm _ ((straight n k).coeff i)] at e
  exact (Nat.mul_le_mul_right _ h.1).trans_lt e

theorem between (hi : i < j)
    (ha : (crossed n k).coeff (i+1) ≤ (straight n k).coeff i)
    (hb : (straight n k).coeff j < (crossed n k).coeff (j+1)) :
    ∃ l, i ≤ l ∧ l < j ∧ Spike n k l := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : (crossed n k).coeff (j+1) ≤ (straight n k).coeff j
    · exact ⟨j,by omega,by omega,h,hb⟩
    obtain ⟨l,hl,hu,hg⟩ := ih (by
      have hne : i ≠ j := by rintro rfl;exact h ha
      omega) (lt_of_not_ge h)
    exact ⟨l,hl,by omega,hg⟩

theorem locate (h : Reversal n k) :
    ∃ i, 5*i+7 < 6*k ∧ Spike n k i ∧ Increase n k i := by
  obtain ⟨a,b,h,_,ha,hb⟩ := h
  obtain ⟨i,_,_,hi⟩ := between h ha.le hb
  exact ⟨i,hi.small,hi,hi.ratio⟩

theorem forced (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∀ᶠ n in atTop, ∀ᶠ k in atTop, ∃ i, 5*i+7 < 12*k ∧ Spike n (2*k) i ∧ Increase n (2*k) i := by
  filter_upwards [Hinge.forced hp h] with n hn
  filter_upwards [hn] with k hk
  rw [show 12*k = 6*(2*k) by omega]
  exact locate hk

theorem single (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ∃ᶠ n in atTop, ∃ᶠ k in atTop, ∀ i, 5*i+7 < 12*k → ¬ Increase n (2*k) i) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra he
  obtain ⟨n,hn,ht⟩ := (h.and_eventually (forced hp he)).exists
  obtain ⟨k,hk,i,hi,_,hg⟩ := (hn.and_eventually ht).exists
  exact hk i hi hg

end
end Theory.KitaevCut.Shade
