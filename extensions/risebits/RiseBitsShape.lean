import RiseBitsApprox

/-!
# Positive contributions and strict rise towards the center
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

namespace Theory.KitaevCut.RiseBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits CutDot
noncomputable section

variable {n j k i s r m l c : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

open Kink OneField ReflectCut BondMoment

variable {u v : V n} {q : ℝ}


def Shape (n : ℕ) : Prop :=
  ∀ q : ℝ, 0 < q → (D q n).det = 0 → ∀ u, Good (D q n) u 0 →
    (∀ i, i ≤ n → 0 < BondMoment.slope u i) ∧
    (∀ i, 2*i+1 < n →
      BondMoment.slope u i < BondMoment.slope u (i+1) ∧
      bond n u (n-1-i) < bond n u i) ∧
    0 < moment u

theorem unscale (hp : 0 < q)
    (h : BondMoment.slope (q • u) i < BondMoment.slope (q • u) (i+1)) :
    BondMoment.slope u i < BondMoment.slope u (i+1) := by
  have a (j : ℕ) : BondMoment.slope (q • u) j = (q*q) * BondMoment.slope u j := by
    rw [BondMoment.slope,mulVec_smul,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,BondMoment.slope,mul_assoc]
  rw [a,a] at h
  exact lt_of_mul_lt_mul_left h (mul_pos hp hp).le

theorem mean (ht : 0 < q) (hu : Good (D q n) u 0)
    (h : ∀ j : ℕ, 2*j+1 < n → BondMoment.slope u j < BondMoment.slope u (j+1))
    (hi : i ≤ n) : BondMoment.slope u 0 ≤ BondMoment.slope u i := by
  have l (j : ℕ) (hj : 2*j ≤ n) : BondMoment.slope u 0 ≤ BondMoment.slope u j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (ih (by omega)).trans (h j (by omega)).le
  by_cases b : 2*i ≤ n
  · exact l i b
  · have e : BondMoment.slope u i = BondMoment.slope u (n-i) := MirrorSite.pair hi ht hu
    rw [e]
    exact l (n-i) (by omega)

theorem positive_moment (hn : 2 ≤ n) (ht : 0 < q) (hu : Good (D q n) u 0)
    (h : ∀ j : ℕ, 2*j+1 < n → BondMoment.slope u j < BondMoment.slope u (j+1)) :
    0 < moment u := by
  have b : (∑ _ ∈ range (n+1), BondMoment.slope u 0) <
      ∑ j ∈ range (n+1), BondMoment.slope u j :=
    sum_lt_sum (fun i hi => mean ht hu h (Nat.le_of_lt_succ (mem_range.mp hi)))
      ⟨1,mem_range.mpr (by omega), h 0 (by omega)⟩
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at b
  have e := value ht hu
  rw [← OneField.total,sum_mulVec,dotProduct_sum] at e
  change q * (∑ j ∈ range (n+1), BondMoment.slope u j) = _ at e
  linarith only [e,mul_lt_mul_of_pos_left b ht]

theorem shape (hn : 2 ≤ n)
    (h : ∀ q : ℝ, 0 < q → (D q n).det = 0 → ∀ u, Good (D q n) u 0 →
      ∀ j, 2*j+1 < n → BondMoment.slope u j < BondMoment.slope u (j+1)) :
    Shape n := by
  intro q ht hr u hu
  have b := h q ht hr u hu
  refine ⟨fun i hi => lt_of_lt_of_le (OneField.first_pos ht hu) (mean ht hu b hi),
    ?_,positive_moment hn ht hu b⟩
  intro j hj
  have a := mul_pos ht (sub_pos.mpr (b j hj))
  rw [difference ht hu (by omega)] at a
  exact ⟨b j hj,by linarith only [a]⟩

end
end Theory.KitaevCut.RiseBits
