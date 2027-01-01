import TailNegativeCert
import CutPlusN22

/-!
# Fixing the tail can reverse the sign of a partial average
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 60000000
set_option Elab.async false
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.TailNegative
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits Prefix
noncomputable section

variable {n j k i m c : ℕ} {p h a : ℤ} {t r x y : ℝ}

/-- The first four bits are free. Of the remaining bits only the first is occupied. -/
def slice (x : Cube 4) : Cube 22 := CutBits.link 18 4 x (Sum.inr (vac 17))

theorem checked :
    test (20192694088917494655355494914-131072,20192694088917494655355494914+131072)
      (ranges (join 14 8 grid22.X) (join 14 8 grid22.Z)) 3 slice < 0 := by
  decide +kernel

structure Reversal (n i k : ℕ) (f : Cube k → Cube n) : Prop where
  bound : ∀ t : ℝ, 0 < t → (D t n).det = 0 → ∀ u, Good (D t n) u 0 →
    1000 * ∑ x, u (f x) * (front t n i *ᵥ u) (f x) < -∑ x, u (f x)^2

theorem reversal_of {w y z : Cube n → ℤ} (hc : Cert p h a w y z) (hi : i < n)
    (f : Cube k → Cube n) (hn : test (p-h,p+h) (ranges w z) i f < 0) :
    Reversal n i k f := ⟨fun _ ht hr _ hu => transfer hc hi ht hr hu f hn⟩

structure Example (n i k : ℕ) (f : Cube k → Cube n) : Prop where
  witness : ∃ (t : ℝ) (u : Cube n → ℝ), 0 < t ∧ (D t n).det = 0 ∧ Good (D t n) u 0 ∧
    0 < u ⬝ᵥ (direction n *ᵥ u) ∧ ∑ x, u (f x) * (front t n i *ᵥ u) (f x) < 0

theorem example_of {f : Cube k → Cube n} (he : Enclosed n p h) (hb : Reversal n i k f) :
    Example n i k f := by
  constructor
  obtain ⟨t,⟨ht,hr⟩,_⟩ := he.1
  obtain ⟨u,hu⟩ := root_witness ht hr
  refine ⟨t,u,ht,hr,hu,he.2.2 t ht hr u hu,?_⟩
  have hp : 0 ≤ ∑ x, u (f x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hp,hb.bound t ht hr u hu]

theorem reversal : Reversal 22 3 4 slice :=
  reversal_of (n := 14+8) (k := 4) (i := 3) (blocks (k := 14) (c := 8) (V := grid22.Y) (R := grid22.J)
    scalar22 blocks22) (by decide : 3 < 14+8) slice checked

theorem counterexample : Example 22 3 4 slice := example_of groupRoot22 reversal

end
end Theory.KitaevCut.TailNegative
