import HingeSignal

/-!
# Generating polynomials with and without a forced flip
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Hinge
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Polynomial

abbrev Colors (n : ℕ) := Cube n → ℕ[X]

def times (M : Count n) (v : Colors n) : Colors n :=
  fun x => ∑ y, C (M x y) * v y

noncomputable def half (n : ℕ) : ℕ → Colors n
  | 0 => fun _ => 1
  | k+1 => fun x => times (natural n) (half n k) x + Polynomial.X * times (marked n) (half n k) x

def straight (n k : ℕ) := ∑ x, half n k x * half n k x
def crossed (n k : ℕ) := ∑ x, half n k x * times (both n) (half n k) x

def put (t : ℝ) : ℕ[X] →+* ℝ := eval₂RingHom (Nat.castRingHom ℝ) t

def vector (t : ℝ) (n k : ℕ) := walk n t ^ k *ᵥ (fun _ => 1)

theorem put_X (t : ℝ) : put t Polynomial.X = t := eval₂_X _ _
theorem put_C (t : ℝ) (a : ℕ) : put t (C a) = (a:ℝ) := eval₂_C (Nat.castRingHom ℝ) t

theorem put_times (t : ℝ) (M : Count n) (v : Colors n) :
    (fun x => put t (times M v x)) = realOf M *ᵥ (fun y => put t (v y)) := by
  funext x
  simp only [times,map_sum,map_mul,put_C]
  rfl

theorem put_half (t : ℝ) (n k : ℕ) :
    (fun x => put t (half n k x)) = vector t n k := by
  induction k with
  | zero => simp [half,vector]
  | succ k ih =>
    have he : vector t n (k+1) = walk n t *ᵥ vector t n k := by
      rw [vector,vector,pow_succ',mulVec_mulVec]
    rw [he,split_walk,add_mulVec,smul_mulVec,← ih,← put_times,← put_times]
    funext x
    simp only [half,map_add,map_mul,put_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem put_straight (t : ℝ) (n k : ℕ) :
    put t (straight n k) = vector t n k ⬝ᵥ vector t n k := by
  rw [← put_half]
  simp only [straight,map_sum,map_mul,dotProduct]

theorem put_crossed (t : ℝ) (n k : ℕ) :
    put t (crossed n k) = vector t n k ⬝ᵥ (J n *ᵥ vector t n k) := by
  have he : realOf (both n) = J n := by ext x y; exact both_eq _ _
  rw [← put_half,← he,← put_times]
  simp only [crossed,map_sum,map_mul,dotProduct]

theorem put_signal (t : ℝ) (n k : ℕ) :
    put t (Polynomial.X * straight n k) - put t (crossed n k) = signal t (vector t n k) := by
  rw [map_mul,put_X,put_straight,put_crossed,signal]

end
end Theory.KitaevCut.Hinge
