import CutDotBlocks

/-!
# Input sizes and rounded overlap values
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

namespace Theory.KitaevCut.RiseBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits CutDot
noncomputable section

variable {n j k i s r m l c : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

noncomputable def fits (k : ℕ) : ∀ c, (Cube c → ℕ) → Bool
  | 0, Z => small width 64 (2^k) (Z ())
  | c+1, Z => fits k c (Z ∘ Sum.inl) && fits k c (Z ∘ Sum.inr)

theorem fit_at {U : Cube c → ℕ} (h : fits k c U = true) (i : Cube c) :
    small width 64 (2^k) (U i) = true := by
  induction c with
  | zero => cases i; exact h
  | succ c ih =>
    rw [fits,Bool.and_eq_true] at h
    cases i with
    | inl i => exact ih (U := U ∘ Sum.inl) h.1 i
    | inr i => exact ih (U := U ∘ Sum.inr) h.2 i

def sample (k c : ℕ) (W : Cube c → ℕ) (j : ℕ) : ℤ :=
  total k c W j / 2^204

end
end Theory.KitaevCut.RiseBits
