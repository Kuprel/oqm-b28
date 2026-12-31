import AccumOdds

/-!
# Integer paths with one distinguished forward mark
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Accum
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Polynomial

noncomputable def copies : ∀ n, Count n :=
  Nat.rec (motive := fun n => Count n) 0 (fun n C =>
    (fromBlocks (1 + C) 0 (first n) C : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℕ))

theorem read_copies (n : ℕ) : realOf (copies n) = forward n := by
  induction n with
  | zero =>
    ext i j
    change (↑(0:ℕ) : ℝ) = 0
    exact Nat.cast_zero
  | succ n ih =>
    rw [forward_succ]
    ext i j
    cases i <;> cases j <;>
      simp only [realOf,copies,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
        fromBlocks_apply₂₂,Matrix.add_apply,Matrix.zero_apply,Nat.cast_zero,Nat.cast_add,first_eq]
    · rw [← ih]
      rw [Matrix.one_apply,Matrix.one_apply]
      simp only [Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
      rfl
    · rw [← ih]
      rfl

/-- An ordinary path with one of its forward marked occurrences distinguished. -/
noncomputable def pick (n : ℕ) : ℕ → Colors n
  | 0 => fun _ => 0
  | k+1 => fun x => times (natural n) (pick n k) x +
      Polynomial.X * times (PinRow.marked n) (pick n k) x +
      2 * Polynomial.X * times (copies n) (half n k) x

def oneSite : ∀ {n}, Colors n → ℕ[X] :=
  @Nat.rec (fun n => Colors n → ℕ[X]) (fun _ => 0)
    (fun n f x => f (x ∘ Sum.inl) + x (Sum.inr (vac n)))

theorem oneSite_put (t : ℝ) (x : Colors n) :
    put t (oneSite x) = singleSum (fun i => put t (x i)) := by
  induction n with
  | zero => exact map_zero _
  | succ n ih =>
    change put t (oneSite (x ∘ Sum.inl) + x (Sum.inr (vac n))) = _
    rw [map_add,ih]
    rfl

theorem places_front (P C : Mat n) (k : ℕ) :
    places P C (k+1) = P * places P C k + C * P ^ k := by
  rw [add_comm k,places_add,places_succ,places_zero,zero_mul,zero_add,pow_zero,
    one_mul,pow_one,add_comm]

theorem eval_pick (n k : ℕ) (t : ℝ) :
    (fun x => put t (pick n k x)) = places (walk n t) ((2*t) • forward n) k *ᵥ free n := by
  induction k with
  | zero => simp [pick,places_zero]; rfl
  | succ k ih =>
    rw [places_front,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,← ih]
    have hv : walk n t ^ k *ᵥ free n = vector t n k := rfl
    rw [hv,split_walk,add_mulVec,smul_mulVec,← read_copies,smul_mulVec,← put_half,← put_times,
      ← put_times,← put_times]
    funext x
    simp only [pick,map_add,map_mul,map_ofNat,put_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

end
end Theory.KitaevCut.Accum
