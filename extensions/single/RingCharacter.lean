import Kitaev.PeriodicDoublet

/-!
# A reflected character on two copies of the physical ring

An occupied site has bit zero after choosing the vacuum of the paper.
The two triangular products differ only by a reflection.
-/

set_option autoImplicit false

namespace Theory.KitaevPauli.Ring.Single
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {N : ℕ}

def leftSign (x : Bits N) (k : ℕ) : ℝ :=
  ∏ i : Fin N, if i.val < k then -z (x i) else 1

def rightSign (x : Bits N) (k : ℕ) : ℝ :=
  ∏ i : Fin N, if N ≤ i.val + k then -z (x i) else 1

theorem right_sq (x : Bits N) (k : ℕ) :
    rightSign x k * rightSign x k = 1 := by
  unfold rightSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  split <;> simp [z_sq]

theorem sign_sq (x : Bits N) : paritySign x * paritySign x = 1 := by
  unfold paritySign
  rw [← Finset.prod_mul_distrib]
  simp [z_sq]

theorem sign_cases (x : Bits N) : paritySign x = 1 ∨ paritySign x = -1 := by
  have h := sign_sq x
  exact eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [sq, h, one_pow])

theorem split_sign (x : Bits N) (k : ℕ) (hk : k ≤ N) :
    leftSign x k * rightSign x (N-k) = paritySign x := by
  unfold leftSign rightSign paritySign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  split <;> split <;> first | omega | ring

theorem complement (x : Bits N) (k : ℕ) (hk : k ≤ N) :
    leftSign x k = paritySign x * rightSign x (N-k) := by
  rw [← split_sign x k hk, mul_assoc, right_sq, mul_one]

@[simp] theorem left_zero (x : Bits N) : leftSign x 0 = 1 := by simp [leftSign]
@[simp] theorem right_zero (x : Bits N) : rightSign x 0 = 1 := by
  simp [rightSign, show ∀ i : Fin N, ¬ N ≤ i.val from fun i => Nat.not_le.mpr i.isLt]
@[simp] theorem left_all (x : Bits N) : leftSign x N = paritySign x := by
  simp [leftSign, paritySign]
@[simp] theorem right_all (x : Bits N) : rightSign x N = paritySign x := by
  simp [rightSign, paritySign]

theorem left_step (x : Bits N) (i : Fin N) :
    leftSign x (i.val+1) = leftSign x i.val * (-z (x i)) := by
  have h (j : Fin N) : (if j.val < i.val + 1 then -z (x j) else 1) =
      (if j.val < i.val then -z (x j) else 1) * (if i = j then -z (x j) else 1) := by
    by_cases he : i = j
    · subst i; simp
    rw [ite_eq_right he, mul_one]
    congr 1
    exact propext (by omega)
  unfold leftSign
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq]

theorem right_step (x : Bits N) (i : Fin N) :
    rightSign x (i.val+1) = rightSign x i.val * (-z (x i.rev)) := by
  have h (j : Fin N) : (if N ≤ j.val + (i.val + 1) then -z (x j) else 1) =
      (if N ≤ j.val + i.val then -z (x j) else 1) * (if i.rev = j then -z (x j) else 1) := by
    have hr := Fin.val_rev i
    by_cases he : i.rev = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left (by omega), ite_eq_right (by omega), one_mul]
    rw [ite_eq_right he, mul_one]
    congr 1
    exact propext (by omega)
  unfold rightSign
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq]

def character (x y : Bits N) : ℝ :=
  ∏ i : Fin N, if x i = 0 then rightSign y i.val else 1

theorem character_swap (x y : Bits N) : character x y = character y x := by
  have expand (u v : Bits N) : character u v =
      ∏ i : Fin N, ∏ j : Fin N,
        if N ≤ i.val + j.val ∧ u i = 0 ∧ v j = 0 then (-1:ℝ) else 1 := by
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : u i = 0
    · rw [ite_eq_left hi]
      unfold rightSign
      refine Finset.prod_congr rfl ?_
      intro j _
      by_cases hj : v j = 0 <;> simp [hi, hj, z, Nat.add_comm]
    simp [hi]
  rw [expand, expand y, Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro i _
  simp only [Nat.add_comm, and_comm]

theorem character_sq (x y : Bits N) : character x y * character x y = 1 := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  split <;> simp [right_sq]

theorem character_flip (x y : Bits N) (i : Fin N) :
    character (flip i x) y = rightSign y i.val * character x y := by
  have h (j : Fin N) : (if flip i x j = 0 then rightSign y j.val else 1) =
      (if i = j then rightSign y j.val else 1) * (if x j = 0 then rightSign y j.val else 1) := by
    by_cases e : i = j
    · subst j
      rw [flip_same, ite_eq_left rfl]
      generalize x i = b
      fin_cases b <;> norm_num [right_sq]
    rw [ite_eq_right e, one_mul, flip_other (Ne.symm e)]
  unfold character
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq]

@[simp] theorem character_vacuum (y : Bits N) : character (fun _ => 1) y = 1 := by
  simp [character]

end
end Theory.KitaevPauli.Ring.Single
