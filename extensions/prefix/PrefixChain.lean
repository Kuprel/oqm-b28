import PrefixBlock

/-!
# The flips, partial charges and complementary tails
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Prefix
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def spin : ∀ n, ℕ → Mat n :=
  Nat.rec (motive := fun n => ℕ → Mat n) (fun _ => 1)
    (fun n f i => Nat.casesOn i (T (n+1)) fun j => up (f j))

def front (t : ℝ) : ∀ n, ℕ → Mat n :=
  Nat.rec (motive := fun n => ℕ → Mat n) (fun _ => t • T 0)
    (fun n f i => Nat.casesOn i (t • T (n+1))
      fun j => t • T (n+1) + up (f j) - (2:ℝ) • edge (T n))

def rest (t : ℝ) (n i : ℕ) : Mat n := D t n - front t n i

theorem spin_start (n : ℕ) : spin n 0 = T n := by cases n <;> rfl
theorem spin_next (n i : ℕ) : spin (n+1) (i+1) = up (spin n i) := rfl

theorem front_start (t : ℝ) (n : ℕ) : front t n 0 = t • T n := by cases n <;> rfl

theorem front_next (t : ℝ) (n i : ℕ) : front t (n+1) (i+1) =
    t • T (n+1) + up (front t n i) - (2:ℝ) • edge (T n) := rfl

theorem rest_next (t : ℝ) (n i : ℕ) : rest t (n+1) (i+1) = up (rest t n i) := by
  rw [rest,decompose,front_next,sub_sub_sub_cancel_right,add_sub_add_left_eq_sub,rest]
  exact lift_sub _ _

theorem rest_end (t : ℝ) (n : ℕ) : rest t n n = -spin n n := by
  induction n with
  | zero =>
    change (t-1) • (1 : Mat 0) - t • (1 : Mat 0) = -1
    module
  | succ n ih =>
    rw [rest_next,spin_next,ih]
    have aux {ι : Type} (A : Sq ι) : lift (-A) = -lift A := by
      ext (i|i) (j|j) <;> simp [lift]
    exact aux _

theorem spin_symm (n i : ℕ) : (spin n i)ᵀ = spin n i := by
  induction n generalizing i with
  | zero => exact transpose_one
  | succ n ih =>
    cases i with
    | zero => rw [spin_start];exact (site zero_lt_one _).tsym
    | succ i => exact lift_symm (ih i)

theorem front_symm (t : ℝ) (n i : ℕ) : (front t n i)ᵀ = front t n i := by
  induction n generalizing i with
  | zero => exact (transpose_smul _ _).trans (by rw [(site zero_lt_one 0).tsym]; rfl)
  | succ n ih =>
    cases i with
    | zero => rw [front_start,transpose_smul,(site zero_lt_one _).tsym]
    | succ i =>
      have hu : (up (front t n i))ᵀ = up (front t n i) := lift_symm (ih i)
      have hv : (edge (T n))ᵀ = edge (T n) := low_symm (site zero_lt_one n).tsym
      rw [front_next,transpose_sub,transpose_add,transpose_smul,transpose_smul,
        (site zero_lt_one _).tsym,hu,hv]

theorem spin_square (n i : ℕ) : spin n i * spin n i = 1 := by
  induction n generalizing i with
  | zero => exact one_mul _
  | succ n ih =>
    cases i with
    | zero => rw [spin_start];exact (site zero_lt_one _).tsq
    | succ i => exact lift_sq (ih i)

end
end Theory.KitaevCut.Prefix
