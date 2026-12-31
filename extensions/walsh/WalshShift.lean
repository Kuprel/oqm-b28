import WalshGround
import FarSignSpin

/-!
# Flipping an input bit changes only the signs of transform entries
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Walsh
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def drop : ∀ {n}, Cube (n+1) → Cube n :=
  @Nat.rec (fun n => Cube (n+1) → Cube n) (fun _ => vac 0)
    (fun _ f => Sum.map f f)

def parity : ∀ {n}, Cube n → ℝ :=
  @Nat.rec (fun n => Cube n → ℝ) (fun _ => 1)
    (fun _ f => Sum.elim f (fun j => -f j))

theorem abs_parity (x : Cube n) : |parity x| = 1 := by
  induction n with
  | zero => exact abs_one
  | succ n ih =>
    cases x with
    | inl j => exact ih j
    | inr j => exact (abs_neg (parity j)).trans (ih j)

theorem flat_at (u : Vec n) (x : Cube (n+1)) : flat u x = u (drop x) := by
  induction n with
  | zero =>
    have he : ∀ x : Cube 0, x = vac 0 := fun x => Subsingleton.elim (α := Unit) _ _
    cases x with
    | inl j => rw [he j];rfl
    | inr j => rw [he j];rfl
  | succ n ih =>
    cases x with
    | inl j => exact ih (kept u) j
    | inr j => exact ih (added u) j

theorem twist_at (u : Vec n) (x : Cube (n+1)) :
    twist u x = parity x * u (drop x) := by
  induction n with
  | zero =>
    have h : twist u = pair u (-u) := twist_z u
    rw [h,← flat_at u x]
    cases x with
    | inl j => exact (one_mul (u j)).symm
    | inr j => exact (neg_one_mul (u j)).symm
  | succ n ih =>
    cases x with
    | inl j => exact (congrFun (keep_twist u) j).trans (ih (kept u) j)
    | inr j =>
      change added (twist u) j = -parity j * added u (drop j)
      rw [add_twist,Pi.neg_apply,ih,neg_mul]

theorem walsh_at (u : Vec (n+1)) (x : Cube (n+1)) :
    walsh u x = walsh (kept u) (drop x) + parity x * walsh (added u) (drop x) := by
  rw [walsh_next,Pi.add_apply,flat_at,twist_at]

theorem flip_factor (i : ℕ) (x : Cube n) : ∃ c : ℝ, |c| = 1 ∧
    ∀ u : Vec n, walsh (u ∘ FarSign.flip n i) x = c * walsh u x := by
  induction n generalizing i with
  | zero => exact ⟨1,abs_one,fun u => (one_mul _).symm⟩
  | succ n ih =>
    cases i with
    | zero =>
      refine ⟨parity x,abs_parity x,fun u => ?_⟩
      change walsh (pair (added u) (kept u)) x = _
      have he : parity x * parity x = 1 := by
        rw [← sq,← sq_abs,abs_parity,one_pow]
      rw [walsh_at,keep_pair,add_pair,walsh_at u,mul_add,← mul_assoc,he,one_mul,add_comm]
    | succ i =>
      obtain ⟨c,hc,hh⟩ := ih i (drop x)
      refine ⟨c,hc,fun u => ?_⟩
      rw [walsh_at,walsh_at u]
      change walsh (kept u ∘ FarSign.flip n i) (drop x) +
        parity x * walsh (added u ∘ FarSign.flip n i) (drop x) = _
      rw [hh,hh];ring

theorem abs_flip (i : ℕ) (u : Vec n) (x : Cube n) :
    |walsh (u ∘ FarSign.flip n i) x| = |walsh u x| := by
  obtain ⟨c,hc,h⟩ := flip_factor i x
  rw [h,abs_mul,hc,one_mul]

end
end Theory.KitaevCut.Walsh
