import InsetGuardReal

/-!
# Splitting the transition into the two letters by parity
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Guard
open Matrix Finset
noncomputable section

variable {s : Dyadic.Data} {n : ℕ} {V : Proposal}

theorem gate (p : Prop) [Decidable p] (f : Fin n → ℝ) :
    (if p then ∑ i, f i else 0) = ∑ i, if p then f i else 0 := by
  by_cases e : p <;> simp [e]

theorem Accepted.off (h : Accepted s n V) (i k : Fin n) (d : s.odd i ≠ s.odd k) :
    base n V.fwd i k = 0 := by
  simp only [base,scale,Matrix.of_apply,(h.input i.isLt).parity _ k.isLt d,
    Int.cast_zero,zero_div]

theorem Accepted.transition (h : Accepted s n V) (t : Bool) (i k : Fin n) :
    (s.trans n t * base n V.fwd) i k =
      if (s.odd i ^^ s.odd k) = t then image s n V.fwd i k else 0 := by
  rw [Matrix.mul_apply]
  simp only [image,scale,Matrix.of_apply,prod,← Fin.sum_univ_eq_sum_range,Int.cast_sum,
    Int.cast_mul,Finset.sum_div]
  rw [gate]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : s.odd j = s.odd k
  · simp only [Dyadic.Data.trans,Matrix.of_apply,e,base,scale,ite_mul,div_mul_div_comm,
      ← pow_add]
    simp
  · rw [h.off j k e,(h.input j.isLt).parity _ k.isLt e]
    simp

theorem Accepted.both (h : Accepted s n V) (i j : Fin n) :
    innerRow (s.trans n false * base n V.fwd) i j +
    innerRow (s.trans n true * base n V.fwd) i j =
    if s.odd i = s.odd j then innerRow (image s n V.fwd) i j else 0 := by
  unfold innerRow
  rw [← Finset.sum_add_distrib,gate]
  apply Finset.sum_congr rfl
  intro k _
  simp only [h.transition]
  cases s.odd i <;> cases s.odd j <;> cases s.odd k <;> simp

theorem Accepted.mixed (h : Accepted s n V) (i j : Fin n) (d : s.odd i ≠ s.odd j) :
    innerRow (base n V.fwd) i j = 0 := by
  apply sum_eq_zero
  intro k _
  by_cases e : s.odd i = s.odd k
  · rw [h.off j k (fun hj => d (e.trans hj.symm))]; simp
  · rw [h.off i k e]; simp

theorem Accepted.shift (h : Accepted s n V) (i j : Fin n) :
    |(1.0125:ℝ)^2 * (innerRow (s.trans n false * base n V.fwd) i j +
      innerRow (s.trans n true * base n V.fwd) i j) -
      innerRow (base n V.fwd) i j + (if i = j then 1 else 0)| ≤ 1/(2*(n:ℝ)) := by
  rw [h.both]
  by_cases d : s.odd i = s.odd j
  · rw [ite_eq_left d]
    exact h.real_gram i j d
  · have e : i ≠ j := fun w => d (by rw [w])
    rw [ite_eq_right d,h.mixed i j d,ite_eq_right e]
    simp

end
end Theory.KitaevCut.Inset.Machine.Guard
