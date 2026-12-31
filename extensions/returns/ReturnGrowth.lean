import ReturnInitial

/-!
# Marking ordinary moves on paths between single occupations

Every ordinary choice has a marked copy. The most choices available
for a marked move, once its site has been chosen, is three.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.Returns
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

open Polynomial

structure Estimates (k m : ℕ) (p : ℕ[X]) : Prop where
  base : p.coeff 0 ≤ m
  upper : p.coeff 1 ≤ 3*k*m
  lower : k*p.coeff 0 ≤ p.coeff 1
  second : k*p.coeff 1 ≤ 2*p.coeff 2 + p.coeff 1

theorem Estimates.addAll {ι : Type} [Fintype ι] {f : ι → ℕ[X]} (hf : ∀ w, Estimates k m (f w)) :
    Estimates k (Fintype.card ι*m) (∑ w, f w) := by
  constructor
  · rw [finsetSum_coeff]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun w _ => (hf w).base)
  · rw [finsetSum_coeff]
    simpa [mul_assoc,mul_left_comm,mul_comm] using
      Finset.sum_le_sum (s := Finset.univ) (fun w _ => (hf w).upper)
  · rw [finsetSum_coeff,finsetSum_coeff,Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => (hf w).lower
  rw [finsetSum_coeff,finsetSum_coeff,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun w _ => (hf w).second

theorem Estimates.move {u v : ℕ[X]} (hu : Estimates k m u) (hv : Estimates k m v)
    (b : Fin 2) : Estimates (k+1) m (advance b u v) := by
  have h1 (p : ℕ[X]) : (X*p).coeff 1 = p.coeff 0 := coeff_X_mul p 0
  have h2 (p : ℕ[X]) : (X*p).coeff 2 = p.coeff 1 := coeff_X_mul p 1
  unfold advance
  split
  · constructor <;> simp only [coeff_add,coeff_X_mul_zero,h1,h2,add_zero]
    · exact hv.base
    · nlinarith only [hv.upper,hv.base,Nat.zero_le m]
    · nlinarith only [hv.lower]
    nlinarith only [hv.second,hv.lower,Nat.zero_le (v.coeff 0)]
  constructor <;> simp only [coeff_add,coeff_X_mul_zero,h1,h2,add_zero]
  · exact hu.base
  · nlinarith only [hu.upper,hu.base,hv.base]
  · nlinarith only [hu.lower,Nat.zero_le (u.coeff 0),Nat.zero_le (v.coeff 0)]
  nlinarith only [hu.lower,hv.lower,hu.second,Nat.zero_le (u.coeff 1),Nat.zero_le (v.coeff 1)]

theorem estimates_visits (n k : ℕ) (u : Config n) :
    Estimates k ((n+3)^k) (visits n k u) := by
  induction k generalizing u with
  | zero =>
    rw [visits]
    constructor <;> simp [targets_le]
  | succ k ih =>
    rw [visits,pow_succ']
    simpa only [Fintype.card_fin] using Estimates.addAll
      (fun j : Fin (n+3) => (ih u).move (ih (turn j u)) (u.1 j))

theorem estimates (n k : ℕ) : Estimates k ((n+3)^(k+1)) (returns n k) := by
  rw [returns,pow_succ']
  simpa only [Fintype.card_fin] using Estimates.addAll
    (fun i => estimates_visits n k (point i))

end
end Theory.KitaevPauli.Ring.Returns
