import SurvivalOrder

/-!
# Ordinary and marked steps on an arbitrary vector
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevPauli.Ring.Terminal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

open Polynomial

def entry (n k j : ℕ) (w : Config n) : ℝ :=
  (table n k w).coeff j

def plain (i : Fin (n+3)) (v : Config n → ℝ) (w : Config n) : ℝ :=
  if w.1 i = 0 then v (turn i w) else v w

def stamp (i : Fin (n+3)) (v : Config n → ℝ) (w : Config n) : ℝ :=
  if w.1 i = 0 then v (turn i w) else v w + v w + v (turn i w)

def scale (n k j : ℕ) (d : ℝ) :=
  ((n+3:ℕ):ℝ)^k * k.choose j * d^j

theorem scale_succ (n k j : ℕ) (d : ℝ) :
    scale n (k+1) (j+1) d =
      ∑ _ : Fin (n+3), (scale n k (j+1) d + d * scale n k j d) := by
  simp only [scale,Nat.choose_succ_succ,Nat.cast_add,pow_succ,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem entry_initial (n k : ℕ) (w : Config n) :
    entry n k 0 w = ((n+3:ℕ):ℝ)^k := by
  induction k generalizing w with
  | zero => simp [entry,table]
  | succ k ih =>
    unfold entry at *
    rw [table,finsetSum_coeff,Nat.cast_sum]
    have h (i : Fin (n+3)) :
        ((advance (w.1 i) (table n k w) (table n k (turn i w))).coeff 0:ℝ) =
        ((n+3:ℕ):ℝ)^k := by
      unfold advance
      split <;> simp [ih]
    rw [Finset.sum_congr (g := fun _ : Fin (n+3) => ((n+3:ℕ):ℝ)^k) rfl (fun i _ => h i)]
    simp [pow_succ']

theorem entry_succ (n k j : ℕ) (w : Config n) :
    entry n (k+1) (j+1) w =
      ∑ i : Fin (n+3), (plain i (entry n k (j+1)) w + stamp i (entry n k j) w) := by
  unfold entry
  rw [table,finsetSum_coeff,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold advance plain stamp
  split <;> simp [coeff_X_mul]

theorem entry_zero (n j : ℕ) (w : Config n) : entry n 0 (j+1) w = 0 := by
  unfold entry
  rw [coeff_eq_zero_of_natDegree_lt ((table_degree n 0 w).trans_lt (Nat.succ_pos j)),Nat.cast_zero]

theorem entry_sum (n k j : ℕ) : ∑ w, entry n k j w = (count n k j:ℝ) := by
  simp [entry,count,polynomial]

end
end Theory.KitaevPauli.Ring.Terminal
