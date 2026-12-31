import PrefixMoment

/-!
# Three commuting symmetric involutions at each interior site
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Prefix
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

section
variable {ι : Type} [Fintype ι] {A B C : Sq ι}

theorem commute_lift (h : A * B = B * A) : lift A * lift B = lift B * lift A := by
  simp [lift,fromBlocks_multiply,h]

theorem commute_diag (h : A * B = B * A) :
    lift A * fromBlocks B 0 0 B = fromBlocks B 0 0 B * lift A := by
  simp [lift,fromBlocks_multiply,h]

theorem commute_first [DecidableEq ι] (B : Sq ι) :
    fromBlocks 0 1 1 0 * fromBlocks B 0 0 B =
      fromBlocks B 0 0 B * fromBlocks 0 1 1 0 := by
  simp [fromBlocks_multiply]
end

theorem commute_right (n i : ℕ) : spin n i * link n i = link n i * spin n i := by
  induction n generalizing i with
  | zero => change _ * 1 = 1 * _; rw [mul_one,one_mul]
  | succ n ih =>
    cases i with
    | zero => exact commute_first (T n)
    | succ i => exact commute_lift (ih i)

theorem commute_left (n i : ℕ) :
    spin n (i+1) * link n i = link n i * spin n (i+1) := by
  induction n generalizing i with
  | zero => change _ * 1 = 1 * _; rw [mul_one,one_mul]
  | succ n ih =>
    cases i with
    | zero =>
      rw [spin_next,spin_start]
      exact commute_diag (A := T n) (B := T n) rfl
    | succ i => exact commute_lift (ih i)

theorem commute_pair (n i : ℕ) :
    link n (i+1) * link n i = link n i * link n (i+1) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero =>
      have h := (commute_right n 0).symm
      rw [spin_start] at h
      exact commute_diag h
    | succ i => exact commute_lift (ih i)

end
end Theory.KitaevCut.Prefix
