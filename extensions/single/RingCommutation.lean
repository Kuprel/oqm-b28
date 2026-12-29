import RingTransform

/-!
# The reflected transform commutes with the periodic charge

The linear and cubic parts use different permutations of the summation
index. The wrap in the linear part cancels because the parities agree.
-/

set_option autoImplicit false

namespace Theory.KitaevPauli.Ring.Single
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {N : ℕ}


theorem string_gauge (x : Bits N) (j : Fin N) :
    (∏ i ∈ Finset.Iio j, z (x i)) * gauge (flip j x) = leftSign x j.val * gauge x := by
  have e : leftSign x j.val = ∏ i ∈ Finset.Iio j, -z (x i) := by
    unfold leftSign
    rw [← Finset.prod_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
  rw [gauge_flip, e, Finset.prod_neg, Fin.card_Iio]
  ring

variable [NeZero N]

def aligned (x y : Bits N) (j : Fin N) : ℝ :=
  leftSign x j.val * rightSign y j.val

def shifted (x y : Bits N) (i : Fin N) : ℝ :=
  leftSign x i.val * rightSign y (i.val+1)

theorem aligned_wrap (x y : Bits N) (h : paritySign x = paritySign y) (i : Fin N) :
    aligned x y (i+1) = leftSign x (i.val+1) * rightSign y (i.val+1) := by
  unfold aligned
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  by_cases he : i.val+1 = N
  · rw [he, Nat.mod_self, left_zero, right_zero, left_all, right_all, h, sign_sq, one_mul]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem shifted_eq (x y : Bits N) (h : paritySign x = paritySign y) (i : Fin N) :
    -z (x i) * aligned x y (i+1) = shifted x y i := by
  rw [aligned_wrap x y h, left_step, shifted]
  calc
    _ = leftSign x i.val * rightSign y (i.val+1) * (z (x i) * z (x i)) := by ring
    _ = _ := by rw [z_sq, mul_one]

theorem aligned_sum (x y : Bits N) (h : paritySign x = paritySign y) :
    ∑ j, aligned x y j = ∑ j, aligned y x j := by
  refine Fintype.sum_equiv (Equiv.neg (Fin N)) _ _ ?_
  intro j
  change aligned x y j = aligned y x (-j)
  unfold aligned
  by_cases e : j = 0
  · simp [e]
  rw [Fin.val_neg, ite_eq_right e, complement x j.val j.isLt.le, h,
      complement y (N-j.val) (by omega), Nat.sub_sub_self j.isLt.le]
  ring

omit [NeZero N] in
theorem shifted_sum (x y : Bits N) (h : paritySign x = paritySign y) :
    ∑ i, shifted x y i = ∑ i, shifted y x i := by
  refine Fintype.sum_equiv Fin.revPerm _ _ ?_
  intro i
  change shifted x y i = shifted y x i.rev
  unfold shifted
  rw [complement x i.val i.isLt.le, complement y i.rev.val i.rev.isLt.le, h, Fin.val_rev,
      show N - (N - (i.val+1)) = i.val+1 by omega, show N - (i.val+1)+1 = N-i.val by omega]
  ring

def overlap (α : ℝ) (x y : Bits N) : ℝ :=
  if paritySign x = paritySign y then
    (gauge x * gauge y * character x y) *
    ((1-α) * ∑ j, aligned x y j - α * ∑ i, shifted x y i)
  else 0

theorem overlap_swap (α : ℝ) (x y : Bits N) : overlap α x y = overlap α y x := by
  unfold overlap
  by_cases h : paritySign x = paritySign y
  · rw [ite_eq_left h, ite_eq_left h.symm, aligned_sum x y h, shifted_sum x y h,
        character_swap x, mul_comm (gauge x)]
  rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem product_entry (α : ℝ) (x y : Bits N) :
    (charge N α * dual N) x y = (overlap α x y : ℂ) := by
  change (charge N α *ᵥ fun u => dual N u y) x = _
  rw [charge_action]
  simp_rw [b_action,dual_entry]
  unfold overlap
  by_cases h : paritySign x = paritySign y
  · rw [ite_eq_left h]
    have aux (i : Fin N) :
        (1-α+α*z (x i)) * ((∏ a ∈ Finset.Iio (i+1), z (x a)) *
          realEntry (flip (i+1) x) y) =
        gauge x * gauge y * character x y *
          ((1-α) * aligned x y (i+1) - α * shifted x y i) := by
      have hne : paritySign (flip (i+1) x) ≠ paritySign y := by
        rw [parity_flip, h]
        rcases sign_cases y with z | z <;> norm_num [z]
      rw [realEntry, ite_eq_right hne, character_flip, ← shifted_eq x y h i]
      unfold aligned
      rw [← mul_assoc _ (gauge (flip (i+1) x) * gauge y),
          ← mul_assoc _ (gauge (flip (i+1) x)), string_gauge]
      ring
    have e : (∑ i, aligned x y (i+1)) = ∑ j, aligned x y j :=
      Fintype.sum_equiv (Equiv.addRight (1:Fin N)) _ _ fun _ => rfl
    have g := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => aux i)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e] at g
    exact_mod_cast g
  rw [ite_eq_right h, Complex.ofReal_zero]
  apply Finset.sum_eq_zero
  intro i _
  have he : paritySign (flip (i+1) x) = paritySign y := by
    rw [parity_flip]
    rcases sign_cases x with a|a <;> rcases sign_cases y with b|b <;> simp_all
  simp [realEntry,he]

theorem commutes (hN : 2 < N) (α : ℝ) :
    charge N α * dual N = dual N * charge N α := by
  have k : (charge N α * dual N)ᴴ = charge N α * dual N := by
    ext x y
    rw [conjTranspose_apply, product_entry, product_entry, Complex.star_def, Complex.conj_ofReal,
        overlap_swap]
  rw [conjTranspose_mul, dual_star, charge_herm (by omega)] at k
  exact k.symm

end
end Theory.KitaevPauli.Ring.Single
