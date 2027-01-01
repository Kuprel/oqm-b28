import SiteProofRoot
import CutSeqStart

/-!
# Two signed flips represent twice the transposed field
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Theory.KitaevCut.SiteBits
open Matrix Filter Set Join KitaevLimit Split TiltField Theory.KitaevCut.Localization
open SiteProof CutBits PackedCut Barrier
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}
set_option exponentiation.threshold 512
variable {X Y Z J F : ℕ} {P H M e : ℤ} {w z f : Cube n → ℤ}

def twins (i : ℕ) (w : Cube n → ℤ) (x : Cube n) : ℤ :=
  term w i i x + term w (i+1) i x

theorem twice (hi : i < n) (w : Cube n → ℤ) (x : Cube n) :
    twins i w x = 2 * lower n i w w x := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      cases x with
      | inl x =>
        change 1 * w (Sum.inr x) + 1 * w (Sum.inr x) = 2 * w (Sum.inr x)
        ring
      | inr x =>
        change 1 * w (Sum.inl x) + (-1) * w (Sum.inl x) = 2 * 0
        ring
    | succ i =>
      have h := Nat.lt_of_succ_lt_succ hi
      cases x with
      | inl x =>
        unfold twins
        erw [termL,termL]
        exact ih h (w ∘ Sum.inl) x
      | inr x =>
        have g := ih h (w ∘ Sum.inr) x
        unfold twins at g ⊢
        erw [termR,termR,lower,Sum.elim_inr]
        linarith only [g]

theorem envelope (hi : i < n) (w z : Cube n → ℤ) (hz : ∀ x, 0 ≤ z x)
    (x : Cube n) :
    lower n i w w x - z (flip n i x) ≤ lower n i (w-z) (w+z) x ∧
    lower n i (w+z) (w-z) x ≤ lower n i w w x + z (flip n i x) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      cases x with
      | inl x => exact ⟨le_rfl,le_rfl⟩
      | inr x =>
        change 0 - z (Sum.inl x) ≤ 0 ∧ 0 ≤ 0 + z (Sum.inl x)
        have := hz (Sum.inl x)
        omega
    | succ i =>
      have h := Nat.lt_of_succ_lt_succ hi
      cases x with
      | inl x =>
        exact ih h (w ∘ Sum.inl) (z ∘ Sum.inl) (fun j => hz (Sum.inl j)) x
      | inr x =>
        have g := ih h (w ∘ Sum.inr) (z ∘ Sum.inr) (fun j => hz (Sum.inr j)) x
        erw [flipR]
        simp only [lower,Sum.elim_inr]
        change -lower n i (w ∘ Sum.inr) (w ∘ Sum.inr) x - (z ∘ Sum.inr) (flip n i x)
          ≤ -lower n i ((w ∘ Sum.inr)+(z ∘ Sum.inr)) ((w ∘ Sum.inr)-(z ∘ Sum.inr)) x ∧
          -lower n i ((w ∘ Sum.inr)-(z ∘ Sum.inr)) ((w ∘ Sum.inr)+(z ∘ Sum.inr)) x
          ≤ -lower n i (w ∘ Sum.inr) (w ∘ Sum.inr) x + (z ∘ Sum.inr) (flip n i x)
        omega

end
end Theory.KitaevCut.SiteBits
