import WalshHalves

/-!
# The constant and alternating extensions at the last bit
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Walsh
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def flat : ∀ {n}, Vec n → Vec (n+1) :=
  @Nat.rec (fun n => Vec n → Vec (n+1)) (fun x => pair x x)
    (fun _ f x => pair (f (kept x)) (f (added x)))

def twist (x : Vec n) : Vec (n+1) := L (n+1) *ᵥ flat x

@[simp] theorem flat_z (x : Vec 0) : flat x = pair x x := rfl

@[simp] theorem keep_flat (x : Vec (n+1)) : kept (flat x) = flat (kept x) := rfl
@[simp] theorem add_flat (x : Vec (n+1)) : added (flat x) = flat (added x) := rfl

@[simp] theorem keep_twist (x : Vec (n+1)) : kept (twist x) = twist (kept x) := by
  rw [twist,keep_L,keep_flat,twist]

@[simp] theorem add_twist (x : Vec (n+1)) : added (twist x) = -twist (added x) := by
  rw [twist,add_L,add_flat,twist]

@[simp] theorem zero_L (x : Vec 0) : L 0 *ᵥ x = x := one_mulVec x
@[simp] theorem zero_T (x : Vec 0) : T 0 *ᵥ x = x := one_mulVec x
@[simp] theorem zero_D (x : Vec 0) (t : ℝ) : D t 0 *ᵥ x = (t-1) • x := by
  rw [D,smul_mulVec,one_mulVec]

@[simp] theorem twist_z (x : Vec 0) : twist x = pair x (-x) := by
  apply halves_eq <;> simp only [twist,flat_z,keep_L,add_L,zero_L,keep_pair,add_pair]

theorem flat_add (x y : Vec n) : flat (x+y) = flat x + flat y := by
  induction n with
  | zero => apply halves_eq <;> simp
  | succ n ih => apply halves_eq <;> simp [ih]

theorem flat_sub (x y : Vec n) : flat (x-y) = flat x - flat y := by
  induction n with
  | zero => apply halves_eq <;> simp
  | succ n ih => apply halves_eq <;> simp [ih]

theorem flat_scale (x : Vec n) (a : ℝ) : flat (a • x) = a • flat x := by
  induction n with
  | zero => apply halves_eq <;> simp
  | succ n ih => apply halves_eq <;> simp [ih]

theorem twist_add (x y : Vec n) : twist (x+y) = twist x + twist y := by
  rw [twist,flat_add,mulVec_add,twist,twist]

theorem twist_sub (x y : Vec n) : twist (x-y) = twist x - twist y := by
  rw [twist,flat_sub,mulVec_sub,twist,twist]

theorem twist_scale (x : Vec n) (a : ℝ) : twist (a • x) = a • twist x := by
  rw [twist,flat_scale,mulVec_smul,twist]

theorem T_flat (x : Vec n) : T (n+1) *ᵥ flat x = flat (T n *ᵥ x) := by
  cases n <;> apply halves_eq <;> simp

theorem T_twist (x : Vec n) : T (n+1) *ᵥ twist x = -twist (T n *ᵥ x) := by
  cases n <;> apply halves_eq <;> simp

end
end Theory.KitaevCut.Walsh
