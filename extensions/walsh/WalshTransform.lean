import WalshAppend

/-!
# A real Walsh transform ordered by reversed prefix parities
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Walsh
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def walsh : ∀ {n}, Vec n → Vec n :=
  @Nat.rec (fun n => Vec n → Vec n) id
    (fun _ f x => flat (f (kept x)) + twist (f (added x)))

theorem walsh_next (x : Vec (n+1)) :
    walsh x = flat (walsh (kept x)) + twist (walsh (added x)) := rfl

theorem walsh_add (x y : Vec n) : walsh (x+y) = walsh x + walsh y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walsh_next,keep_add,add_add,ih,ih,flat_add,twist_add,walsh_next x,walsh_next y]
    abel

theorem walsh_sub (x y : Vec n) : walsh (x-y) = walsh x - walsh y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walsh_next,keep_sub,add_sub,ih,ih,flat_sub,twist_sub,walsh_next x,walsh_next y]
    abel

theorem walsh_scale (x : Vec n) (a : ℝ) : walsh (a • x) = a • walsh x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walsh_next,keep_scale,add_scale,ih,ih,flat_scale,twist_scale,walsh_next x,smul_add]

theorem walsh_dot (x y : Vec n) :
    walsh x ⬝ᵥ walsh y = (2:ℝ)^n * (x ⬝ᵥ y) := by
  induction n with
  | zero => rw [pow_zero,one_mul];rfl
  | succ n ih =>
    rw [walsh_next,walsh_next y,add_dotProduct,dotProduct_add,dotProduct_add,flat_dot,
      cross_dot,dotProduct_comm (twist _) (flat _),cross_dot,twist_dot,ih,ih,pair_dot x]
    ring

theorem walsh_T (x : Vec n) : walsh (T n *ᵥ x) = L n *ᵥ walsh x := by
  cases n with
  | zero => rw [zero_L,zero_T]
  | succ n =>
    rw [walsh_next,keep_T,add_T,walsh_next x,mulVec_add]
    unfold twist
    rw [mulVec_mulVec,L_sq,one_mulVec]
    exact add_comm _ _

theorem walsh_D (x : Vec n) (t : ℝ) : D t n *ᵥ walsh x = walsh (D t n *ᵥ x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walsh_next,walsh_next (D t (n+1) *ᵥ x),keep_D,add_D,mulVec_add,D_flat,D_twist,
      walsh_add,walsh_sub,walsh_sub,walsh_scale,walsh_scale,walsh_scale,walsh_T,
      flat_add,flat_scale,twist_sub,twist_sub,twist_scale,twist_scale,ih,ih]
    abel

end
end Theory.KitaevCut.Walsh
