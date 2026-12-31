import PrefixVectors

/-!
# The unit involution removed between consecutive partial charges
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Prefix
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def twin (A : Mat n) : Mat (n+1) := fromBlocks A 0 0 A

def link : ∀ n, ℕ → Mat n :=
  Nat.rec (motive := fun n => ℕ → Mat n) (fun _ => 1)
    (fun n f i => Nat.casesOn i (twin (T n)) fun j => up (f j))

theorem link_symm (n i : ℕ) : (link n i)ᵀ = link n i := by
  induction n generalizing i with
  | zero => exact transpose_one
  | succ n ih =>
    cases i with
    | zero =>
      have aux {ι : Type} {A : Sq ι} (h : Aᵀ = A) :
          (fromBlocks A 0 0 A)ᵀ = fromBlocks A 0 0 A := by
        simp [fromBlocks_transpose,h]
      exact aux (site zero_lt_one n).tsym
    | succ i => exact lift_symm (ih i)

theorem link_square (n i : ℕ) : link n i * link n i = 1 := by
  induction n generalizing i with
  | zero => exact one_mul _
  | succ n ih =>
    cases i with
    | zero =>
      have aux {ι : Type} [Fintype ι] [DecidableEq ι] {A : Sq ι} (h : A*A = 1) :
          (fromBlocks A 0 0 A)*(fromBlocks A 0 0 A) = 1 := by
        simp [fromBlocks_multiply,h]
      exact aux (site zero_lt_one n).tsq
    | succ i => exact lift_sq (ih i)

theorem up_sub (A B : Mat n) : up (A-B) = up A - up B := (lift_sub _ _).symm

theorem up_scale (A : Mat n) (t : ℝ) : up (t • A) = t • up A := by
  have aux {ι : Type} (B : Sq ι) : lift (t • B) = t • lift B := by
    ext (i|i) (j|j) <;> simp [lift]
  exact aux _

theorem twin_eq (A : Mat n) : twin A = up A + (2:ℝ) • edge A := by
  have aux {ι : Type} (B : Sq ι) :
      fromBlocks B 0 0 B = lift B + (2:ℝ) • low B := by
    ext (i|i) (j|j) <;> simp [low,lift]
    ring
  exact aux _

theorem front_diff (t : ℝ) (hi : i < n) :
    front t n (i+1) - front t n i =
      (1+t) • spin n (i+1) - link n i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [front_next,front_start,front_start,spin_next,spin_start,up_scale]
      change _ = (1+t) • up (T n) - twin (T n)
      rw [twin_eq]; module
    | succ i =>
      rw [front_next,front_next,sub_sub_sub_cancel_right,add_sub_add_left_eq_sub,
        ← up_sub,ih (Nat.lt_of_succ_lt_succ hi),up_sub,up_scale]
      rfl

def bridge (u : Vec n) (i : ℕ) := link n i *ᵥ u

theorem bridge_unit {u : Vec n} (hu : Good (D t n) u 0) (i : ℕ) :
    bridge u i ⬝ᵥ bridge u i = 1 := by
  unfold bridge
  rw [← symm_dot (link_symm n i),mulVec_mulVec,link_square,one_mulVec,hu.unit]

theorem step (t : ℝ) (u : Vec n) (hi : i < n) :
    bridge u i = (1+t) • axis u (i+1) - (part t u (i+1) - part t u i) := by
  unfold bridge axis part
  rw [← sub_mulVec,front_diff t hi,sub_mulVec,smul_mulVec,sub_sub_cancel]

end
end Theory.KitaevCut.Prefix
