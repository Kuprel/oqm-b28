import RingCharacter

/-!
# The reflection and Fourier transform interchanging the two parity sectors
-/

set_option autoImplicit false

namespace Theory.KitaevPauli.Ring.Single
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {N : ℕ}


def realEntry (x y : Bits N) : ℝ :=
  if paritySign x = paritySign y then 0 else gauge x * gauge y * character x y

def dual (N : ℕ) : Matrix (Bits N) (Bits N) ℂ :=
  .of fun x y => (realEntry x y : ℂ)

@[simp] theorem dual_entry (x y : Bits N) : dual N x y = (realEntry x y : ℂ) := rfl

theorem realEntry_swap (x y : Bits N) : realEntry x y = realEntry y x := by
  unfold realEntry
  simp only [character_swap x y, eq_comm (a := paritySign x), mul_comm (gauge x)]

theorem dual_star (N : ℕ) : (dual N)ᴴ = dual N := by
  ext x y
  simp only [conjTranspose_apply, dual_entry, Complex.star_def, Complex.conj_ofReal, realEntry_swap y x]

def toggleSite (i : Fin N) : Bits N ≃ Bits N :=
  ⟨flip i, flip i, flip_twice i, flip_twice i⟩

private theorem separates (x y : Bits N) (h : paritySign x = paritySign y) (ne : x ≠ y) :
    ∃ i : Fin N, rightSign x i.val * rightSign y i.val = -1 := by
  by_contra! eq
  have each (k : ℕ) (h₁ : k ≤ N) : rightSign x k = rightSign y k := by
    by_cases ht : k = N
    · rwa [ht, right_all, right_all]
    have e := eq ⟨k,by omega⟩
    change rightSign x k * rightSign y k ≠ -1 at e
    have sq : rightSign x k ^ 2 = rightSign y k ^ 2 := by simp only [sq, right_sq]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ sq with a|a
    · exact a
    exact (e (by rw [a, neg_mul, right_sq])).elim
  apply ne
  funext j
  let i := j.rev
  have e := each (i.val + 1) (by omega)
  rw [right_step, right_step, each i.val i.isLt.le] at e
  have hz : rightSign y i.val ≠ 0 := by
    intro he
    have := right_sq y i.val
    simp [he] at this
  have he := neg_injective (mul_left_cancel₀ hz e)
  rw [show i.rev = j from Fin.rev_involutive j] at he
  generalize x j = a at *
  generalize y j = b at *
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num [z] at he

variable [NeZero N]

private theorem vanish (x y : Bits N) (ne : x ≠ y) :
    ∑ u, realEntry x u * realEntry u y = 0 := by
  have atRow (u : Bits N) : realEntry x u * realEntry u y =
      if paritySign u = paritySign x ∨ paritySign u = paritySign y then 0
      else gauge x * gauge y * character u x * character u y := by
    rw [realEntry_swap x]
    unfold realEntry
    by_cases h : paritySign u = paritySign x
    · simp [h]
    by_cases k : paritySign u = paritySign y
    · simp [k]
    simp only [h,k, ite_false, or_self]
    linear_combination gauge x * gauge y * character u x * character u y * gauge_sq u
  simp_rw [atRow]
  by_cases h : paritySign x = paritySign y
  · obtain ⟨i,hi⟩ := separates x y h ne
    let f (u : Bits N) := if paritySign u = paritySign x ∨ paritySign u = paritySign y then 0
      else gauge x * gauge y * character u x * character u y
    have ef : ∑ u, f u = -∑ u, f u := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv ((toggleSite i).trans (toggleSite 0)) _ _ ?_
      intro u
      change f u = - f (flip 0 (flip i u))
      unfold f
      simp only [parity_flip, neg_neg, character_flip, Fin.val_zero, right_zero, one_mul]
      split
      · simp
      linear_combination gauge x * gauge y * character u x * character u y * hi
    change ∑ u, f u = 0
    linarith
  apply Finset.sum_eq_zero
  intro i _
  apply ite_eq_left
  rcases sign_cases i with a | a <;> rcases sign_cases x with b | b <;>
    rcases sign_cases y with c | c <;> simp_all

private theorem count (x : Bits N) :
    ∑ u, realEntry x u * realEntry u x = (2:ℝ)^(N-1) := by
  let f (u : Bits N) := realEntry x u * realEntry u x
  have step (u : Bits N) : f u = if paritySign u = paritySign x then 0 else 1 := by
    unfold f
    rw [realEntry_swap x]
    unfold realEntry
    split
    · simp
    rw [mul_mul_mul_comm, character_sq, mul_one, mul_mul_mul_comm, gauge_sq, gauge_sq, one_mul]
  have pairs (u : Bits N) : f u + f (flip 0 u) = 1 := by
    rw [step,step,parity_flip]
    rcases sign_cases u with a | a <;> rcases sign_cases x with b | b <;> norm_num [a,b]
  have he : (∑ u, f (flip 0 u)) = ∑ u, f u :=
    Fintype.sum_equiv (toggleSite 0) _ _ (fun _ => rfl)
  have e : (∑ u, f u) + ∑ u, f u = (2:ℝ)^N := by
    conv_lhs => rhs; rw [← he]
    rw [← Finset.sum_add_distrib]
    simp [pairs, Bits]
  have heq : (2:ℝ)^(N-1) * 2 = 2^N := by rw [← pow_succ, Nat.sub_add_cancel (NeZero.one_le)]
  rw [← heq] at e
  change ∑ u, f u = _
  linarith

theorem dual_square (N : ℕ) [NeZero N] :
    dual N * dual N = ((2:ℂ)^(N-1)) • 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [dual_entry, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  by_cases h : x = y
  · subst y; rw [count]; simp
  rw [vanish x y h, ite_eq_right h, mul_zero, Complex.ofReal_zero]

end
end Theory.KitaevPauli.Ring.Single
