import LaneStripes

/-!
# Transposing packed rows with a binary network
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

/-- The top `k` bits of the column index are left untouched. -/
def turn : (n : ℕ) → ℕ → (Cube n → ℕ) → Cube n → ℕ :=
  Nat.rec (motive:=fun n => ℕ → (Cube n → ℕ) → Cube n → ℕ) (fun _ f => f)
    (fun n r k f =>
      let l := r (k+1) (fun i => f (.inl i))
      let h := r (k+1) (fun i => f (.inr i))
      Sum.elim (fun i => interleave (width n) k (l i) (h i))
        (fun i => interleave (width n) k (l i >>> width n) (h i >>> width n)))

theorem place_inl (i : Cube n) : place (n+1) (.inl i) = place n i := rfl
theorem place_inr (i : Cube n) : place (n+1) (.inr i) = width n + place n i := rfl

theorem double_step (t w s : ℕ) : t*(w+w)+s = t*2*w+s := by ring
theorem odd_step (t w s : ℕ) : w + (t*(w+w)+s) = (t*2+1)*w+s := by ring

theorem turn_bit {k t p : ℕ} (ht : t < 2^k) (hp : p < 64)
    (Y : Cube n → ℕ) (i j : Cube n) :
    (turn n k Y i).testBit (t*width n+(place n j+p)) =
      (Y j).testBit (t*width n+(place n i+p)) := by
  induction n generalizing k t with
  | zero => cases i; cases j; rfl
  | succ n ih =>
    have he : t*2 < 2^(k+1) := by rw [pow_succ]; omega
    have ho : t*2+1 < 2^(k+1) := by rw [pow_succ]; omega
    have hv (u : Cube n) : place n u+p < width n := by have := place_bound n u; omega
    rw [width_next]
    cases i <;> cases j
    · rename_i i j
      erw [place_inl,place_inl,interleave_left _ _ _ _ ht (hv j),double_step,ih he]
      rw [double_step,place_inl]
    · rename_i i j
      erw [place_inl,place_inr,add_assoc (width n),interleave_right _ _ _ _ ht (hv j),
        double_step,ih he]
      rw [double_step]
    · rename_i i j
      erw [place_inr,place_inl,interleave_left _ _ _ _ ht (hv j),
        Nat.testBit_shiftRight,odd_step,ih ho]
      congr 1
      ring
    · rename_i i j
      erw [place_inr,place_inr,add_assoc (width n) (place n j),
        interleave_right _ _ _ _ ht (hv j),Nat.testBit_shiftRight,odd_step,ih ho]
      congr 1
      ring

theorem turn_digit (Y : Cube n → ℕ) (i j : Cube n) :
    digit n (turn n 0 Y i) j = digit n (Y j) i := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [digit,digit,Nat.testBit_and,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  by_cases hp : p < 64
  · have h := turn_bit (k:=0) (t:=0) (by decide) hp Y i j
    simpa [hp] using h
  simp [hp]

end
end Theory.KitaevCut.Lane
