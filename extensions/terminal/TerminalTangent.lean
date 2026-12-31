import TerminalLower

/-!
# A tangent estimate for removing marks
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevPauli.Ring.Terminal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

/-- The linear term subtracted when a marked move is replaced by an ordinary one.
At `j+1` marks a path with `j` marks has `k-j` positions for its new mark. -/
def debit (n k : ℕ) : ℕ → Config n → ℝ
  | 0, _ => 0
  | j+1, w => ((k:ℝ)-j) * entry n k j w

theorem entry_start (n k : ℕ) (w : Config n) :
    entry n (k+1) 0 w = ∑ i : Fin (n+3), plain i (entry n k 0) w := by
  simp [plain,entry_initial,pow_succ']

theorem debit_succ (n k j : ℕ) (w : Config n) :
    debit n (k+1) (j+1) w =
      ∑ i : Fin (n+3), (plain i (debit n k (j+1)) w + stamp i (debit n k j) w +
        plain i (entry n k j) w) := by
  cases j with
  | zero =>
    rw [debit,entry_start,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold plain stamp
    simp only [debit,Nat.cast_add_one,Nat.cast_zero]
    split <;> ring
  | succ j =>
    rw [debit,entry_succ,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold plain stamp
    simp only [debit,Nat.cast_add_one]
    split <;> ring

def tangent (n k j : ℕ) (a t : ℝ) (w : Config n) :=
  (1+t)*entry n k j w - 2*a*debit n k j w

/-- One occupied jump carries two units of the penalty. Each stationary choice
at an empty site carries one. A marked jump at an empty site carries none. -/
def shifted (i : Fin (n+3)) (a t : ℝ) (v : ℝ → Config n → ℝ) (w : Config n) :=
  if w.1 i = 0 then v (t-2*a) (turn i w)
  else 2*v (t-a) w + v t (turn i w)

theorem tangent_step (n k j : ℕ) (a t : ℝ) (w : Config n) :
    tangent n (k+1) (j+1) a t w =
      ∑ i : Fin (n+3), (plain i (tangent n k (j+1) a t) w +
        shifted i a t (tangent n k j a) w) := by
  rw [tangent,entry_succ,debit_succ,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold plain shifted tangent stamp
  split <;> ring

end
end Theory.KitaevPauli.Ring.Terminal
