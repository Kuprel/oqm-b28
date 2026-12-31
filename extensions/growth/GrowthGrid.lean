import GrowthGain

/-!
# How far a large ratio propagates along the sparse grid
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Growth
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Probe Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

/-- The test uses only two consecutive integer coefficients per sample. -/
def Calm (m d : ℕ) : Prop :=
  ∀ i, 0 < i → i ≤ extent m → Quiet (sizeIndex m) (steps (sizeIndex m)) d (mark m i)

/-- All the individual steps fail the ratio test, including the unsampled ones. -/
def Run (m d i : ℕ) : Prop :=
  0 < i ∧ i + m/d < extent m ∧
  (∀ j, mark m i ≤ j → j ≤ mark m (i+m/d) →
    ¬ Quiet (sizeIndex m) (steps (sizeIndex m)) (2*d) j) ∧
  ∀ l, i ≤ l → l ≤ i+m/d → ¬ PassAt m l

theorem mark_pos (hm : 0 < m) (hi : 0 < i) : 0 < mark m i := by
  unfold mark
  positivity

theorem mark_mono (m : ℕ) (h : i ≤ j) : mark m i ≤ mark m j := Nat.mul_le_mul_left _ h

theorem span (hm : 0 < m) : 6*mark m m = steps (sizeIndex m) := by
  rw [steps,size_eq hm,mark]
  ring

theorem small_mark (hm : 0 < m) (h : j ≤ m) : 6*mark m j ≤ steps (sizeIndex m) :=
  (Nat.mul_le_mul_left _ (mark_mono m h)).trans_eq (span hm)

theorem capacity (hd : 4 ≤ d) (hm : 8*d ≤ m) :
    400*(2*d)^2 ≤ sizeIndex m+3 := by
  rw [size_eq (show 0 < m by omega)]
  nlinarith only [Nat.pow_le_pow_left hm 2, Nat.zero_le (d^2)]

theorem reach (hm : 0 < m) (d i : ℕ) :
    4*d*(mark m (i+m/d)-mark m i) ≤ steps (sizeIndex m) := by
  rw [← span hm,mark,mark,mark,Nat.mul_add,Nat.add_sub_cancel_left,
    show 4*d*(216*m^3*(m/d)) = 4*(216*m^3*(d*(m/d))) by ring]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_div_le m d))).trans (by omega)

theorem violation (hm : 0 < m) (hi : 0 < i) (hij : mark m i ≤ j)
    (hb : 6*j ≤ steps (sizeIndex m)) (hj : j ≤ mark m (i+m/d))
    (hv : ¬ Quiet (sizeIndex m) (steps (sizeIndex m)) d (mark m i)) :
    ¬ Quiet (sizeIndex m) (steps (sizeIndex m)) (2*d) j := by
  have ha := mark_pos hm hi
  rw [quiet_iff _ _ ha (by omega)] at hv
  rw [quiet_iff _ _ (by omega) (by omega),Nat.cast_mul,Nat.cast_ofNat]
  exact not_le.mpr (spread _ hij (by omega) (not_le.mp hv)
    ((Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hj _)).trans (reach hm d i)))

theorem run_of_violation (hd : 4 ≤ d) (hm : 8*d ≤ m) (hi : 0 < i)
    (hb : i ≤ extent m) (hv : ¬ Quiet (sizeIndex m) (steps (sizeIndex m)) d (mark m i)) :
    Run m d i := by
  have hm0 : 0 < m := by omega
  have fail : ∀ l, i ≤ l → l ≤ i+m/d → l ≤ m → ¬ PassAt m l := by
    intro l ha hl hle hp
    have hs := small_mark hm0 hle
    exact violation hm0 hi (mark_mono m ha) hs (mark_mono m hl) hv
      (pass_quiet (by omega) (capacity hd hm) (mark_pos hm0 (hi.trans_le ha)) hs hp)
  have he := extent_le m
  have ht : i+m/d < extent m :=
    lt_of_not_ge fun h => fail _ hb h he (in_good.mp (extent_good m)).2
  have hs := small_mark hm0 (ht.le.trans he)
  exact ⟨hi,ht,fun j ha hl => violation hm0 hi ha (by omega) hl hv,
    fun l ha hl => fail l ha hl (by omega)⟩

end
end Theory.KitaevPauli.Ring.Growth
