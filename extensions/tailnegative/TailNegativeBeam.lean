import TailNegativeInterval
import PrefixVectors

/-!
# Bound a partial charge component by component
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.TailNegative
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits Prefix
noncomputable section

variable {n j k i m c : ℕ} {p h a : ℤ} {t r x y : ℝ}

theorem left (u : Cube (n+1) → ℝ) (x : Cube n) :
    (front t (n+1) (i+1) *ᵥ u) (Sum.inl x) =
    t*u (Sum.inr x) + (front t n i *ᵥ (u ∘ Sum.inl)) x := by
  rw [front_next,sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec]
  have e : (T (n+1) *ᵥ u) (Sum.inl x) = u (Sum.inr x) := flipHead_mul (n+1) u (Sum.inl x)
  change t*(T (n+1) *ᵥ u) (Sum.inl x) + (Prefix.up (front t n i) *ᵥ u) (Sum.inl x) -
    2 * (Prefix.edge (T n) *ᵥ u) (Sum.inl x) = _
  rw [e]
  change Cube n ⊕ Cube n → ℝ at u
  change t*u (Sum.inr x) + (fromBlocks (front t n i) 0 0 (-front t n i) *ᵥ u) (Sum.inl x) -
    2 * (fromBlocks 0 0 0 (T n) *ᵥ u) (Sum.inl x) = _
  rw [fromBlocks_mulVec,fromBlocks_mulVec]
  simp
  rfl

theorem right (u : Cube (n+1) → ℝ) (x : Cube n) :
    (front t (n+1) (i+1) *ᵥ u) (Sum.inr x) =
    t*u (Sum.inl x) - (front t n i *ᵥ (u ∘ Sum.inr)) x -
      2*u (Sum.inr (flipHead n x)) := by
  rw [front_next,sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec]
  have e : (T (n+1) *ᵥ u) (Sum.inr x) = u (Sum.inl x) := flipHead_mul (n+1) u (Sum.inr x)
  change t*(T (n+1) *ᵥ u) (Sum.inr x) + (Prefix.up (front t n i) *ᵥ u) (Sum.inr x) -
    2 * (Prefix.edge (T n) *ᵥ u) (Sum.inr x) = _
  rw [e]
  change Cube n ⊕ Cube n → ℝ at u
  change t*u (Sum.inl x) + (fromBlocks (front t n i) 0 0 (-front t n i) *ᵥ u) (Sum.inr x) -
    2 * (fromBlocks 0 0 0 (T n) *ᵥ u) (Sum.inr x) = _
  rw [fromBlocks_mulVec,fromBlocks_mulVec]
  simp only [Sum.elim_inr,neg_mulVec,zero_mulVec,zero_add,Pi.neg_apply,flipHead_mul,
    Function.comp_apply,sub_eq_add_neg]
  rfl

noncomputable def beam (B : Box) : ∀ n, ℕ → (Cube n → Box) → Cube n → Box
  | 0, _, U => fun x => times B (U x)
  | n+1, 0, U => fun x => times B (U (flipHead (n+1) x))
  | n+1, i+1, U => Sum.elim
    (fun x => plus (times B (U (Sum.inr x))) (beam B n i (U ∘ Sum.inl) x))
    (fun x => minus (minus (times B (U (Sum.inl x))) (beam B n i (U ∘ Sum.inr) x))
      (times (2*den,2*den) (U (Sum.inr (flipHead n x)))))

theorem beam_bound {B : Box} (ht : Holds B (den*t)) (hi : i < n)
    {u : Cube n → ℝ} {U : Cube n → Box} (hu : ∀ x, Holds (U x) (u x)) (x : Cube n) :
    Holds (beam B n i U x) (den*(front t n i *ᵥ u) x) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [beam,front_start,smul_mulVec,Pi.smul_apply,smul_eq_mul,flipHead_mul,← mul_assoc]
      exact ht.times (hu _)
    | succ i =>
      cases x with
      | inl x =>
        rw [beam,Sum.elim_inl,left,mul_add,← mul_assoc]
        exact (ht.times (hu _)).plus
          (ih (by omega) (u := u ∘ Sum.inl) (U := U ∘ Sum.inl) (fun y => hu _) x)
      | inr x =>
        rw [beam,Sum.elim_inr,right,mul_sub,mul_sub,← mul_assoc,← mul_assoc (den:ℝ) 2,
          mul_comm (den:ℝ) 2]
        have he : Holds (2*den,2*den) (2*(den:ℝ)) := by
          simpa only [Int.cast_mul,Int.cast_ofNat] using Holds.point (2*den)
        exact ((ht.times (hu _)).minus
          (ih (by omega) (u := u ∘ Sum.inr) (U := U ∘ Sum.inr) (fun y => hu _) x)).minus
            (he.times (hu _))

end
end Theory.KitaevCut.TailNegative
