import BoxRiseEnergy

/-!
# Localizing each rise to its own row of the triangle
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.BoxRise
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo Filter Boxes PathGap
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

def broken (n i : ℕ) : Prop :=
  ∃ j ≤ i, entry n (trials n) (i+1) j * entry n (trials n) i (j+1) <
    entry n (trials n) i j * entry n (trials n) (i+1) (j+1)

def failed (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (width n)).filter (broken n)).card

theorem stable (h : i < width n) (ht : ¬ broken n i) (hj : j ≤ i+1) :
    (trials n).choose i * entry n (trials n) (i+1) j ≤
    (trials n).choose (i+1) * entry n (trials n) i j := by
  have hh := half n
  have hb : entry n (trials n) i 0 * entry n (trials n) (i+1) j ≤
      entry n (trials n) (i+1) 0 * entry n (trials n) i j := by
    induction j with
    | zero => exact (mul_comm _ _).le
    | succ j ih =>
      exact glue (ih (by omega)) (le_of_not_gt fun hc => ht ⟨j,by omega,hc⟩)
        (inside n (by omega))
  simp only [first_column,bin2,Nat.choose_zero_right,mul_one] at hb
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(n+2)*(n+3)^trials n by positivity)
  rw [← mul_assoc,← mul_assoc]
  exact hb

theorem locate (h : i < width n) (hr : rises n i) : broken n i := by
  by_contra ht
  apply hr
  have he := stable h ht le_rfl
  rw [swap n _ i (i+1)] at he
  have hf := stable h ht (Nat.le_succ i)
  unfold Ratio
  calc
    _ = (trials n).choose i * ((trials n).choose i * entry n (trials n) (i+1) (i+1)) := by ring
    _ ≤ (trials n).choose i * ((trials n).choose (i+1) * entry n (trials n) (i+1) i) :=
      Nat.mul_le_mul_left _ he
    _ = (trials n).choose (i+1) * ((trials n).choose i * entry n (trials n) (i+1) i) := by ring
    _ ≤ (trials n).choose (i+1) * ((trials n).choose (i+1) * entry n (trials n) i i) :=
      Nat.mul_le_mul_left _ hf
    _ = _ := by ring

theorem distinct (n : ℕ) : count n (width n) ≤ failed n := by
  classical
  apply Finset.card_le_card
  intro i hi
  obtain ⟨h,hr⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨h,locate (Finset.mem_range.mp h) hr⟩

end
end Theory.KitaevPauli.Ring.BoxRise
