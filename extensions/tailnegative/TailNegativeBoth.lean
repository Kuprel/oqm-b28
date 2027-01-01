import TailNegativeTree
import TailNegativeCase

/-!
# Contrast the full and the conditional averages at the same root
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.TailNegative
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits Prefix
noncomputable section

variable {n j k i m c : ℕ} {p h a : ℤ} {t r x y : ℝ}
open ReflectCut CutDot RiseBits
variable {W Z : Cube c → ℕ} {s b : ℤ} {A B H J : Box}
set_option maxRecDepth 16384

theorem positive_of (hf : fits 14 8 grid22.Z = true)
    (e0_0 : sample 14 8 grid22.X 0 = 1155981)
    (e1_0 : sample 14 7 (grid22.X ∘ Sum.inl) 0 = 1507872)
    (e1_1 : sample 14 7 (grid22.X ∘ Sum.inr) 0 = 159789)
    (e2_0 : sample 14 6 ((grid22.X ∘ Sum.inl) ∘ Sum.inl) 0 = 1788757)
    (e2_1 : sample 14 6 ((grid22.X ∘ Sum.inr) ∘ Sum.inl) 0 = 72620)
    (e2_2 : sample 14 6 ((grid22.X ∘ Sum.inl) ∘ Sum.inr) 0 = 230607)
    (e2_3 : sample 14 6 ((grid22.X ∘ Sum.inr) ∘ Sum.inr) 0 = 84590)
    (e3_0 : sample 14 5 (((grid22.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 0 = 2001059)
    (e3_1 : sample 14 5 (((grid22.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 0 = 32990)
    (e3_2 : sample 14 5 (((grid22.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 0 = 107617)
    (e3_3 : sample 14 5 (((grid22.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 0 = 51753)
    (e3_4 : sample 14 5 (((grid22.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 0 = 292028)
    (e3_5 : sample 14 5 (((grid22.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 0 = 36135)
    (e3_6 : sample 14 5 (((grid22.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 0 = 118854)
    (e3_7 : sample 14 5 (((grid22.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 0 = 31988)
    : Positive 22 3 := by
  let B : Box := (20192694088917494655355494914-131072,20192694088917494655355494914+131072)
  have b3_0 := leaf B e3_0
  have b3_1 := leaf B e3_1
  have b3_2 := leaf B e3_2
  have b3_3 := leaf B e3_3
  have b3_4 := leaf B e3_4
  have b3_5 := leaf B e3_5
  have b3_6 := leaf B e3_6
  have b3_7 := leaf B e3_7
  have b2_0 := node e2_0 b3_0 b3_4
  have b2_1 := node e2_1 b3_1 b3_5
  have b2_2 := node e2_2 b3_2 b3_6
  have b2_3 := node e2_3 b3_3 b3_7
  have b1_0 := node e1_0 b2_0 b2_2
  have b1_1 := node e1_1 b2_1 b2_3
  have b0_0 := node e0_0 b1_0 b1_1
  exact good_grid (k := 14) (c := 8) (V := grid22.Y) (R := grid22.J)
    (by decide) scalar22 blocks22 hf b0_0 (by decide +kernel)

structure Opposite (n i k : ℕ) (f : Cube k → Cube n) : Prop where
  witness : ∃ (t : ℝ) (u : Cube n → ℝ), 0 < t ∧ (D t n).det = 0 ∧ Good (D t n) u 0 ∧
    0 < u ⬝ᵥ (direction n *ᵥ u) ∧ 0 < u ⬝ᵥ (front t n i *ᵥ u) ∧
    1000 * ∑ x, u (f x) * (front t n i *ᵥ u) (f x) < -∑ x, u (f x)^2

theorem both_of {f : Cube k → Cube n} (ex : Example n i k f) (hp : Positive n i)
    (hr : Reversal n i k f) : Opposite n i k f := by
  constructor
  obtain ⟨q,u,hq,hz,hu,hg,_⟩ := ex.witness
  exact ⟨q,u,hq,hz,hu,hg,hp.prop q hq hz u hu,hr.bound q hq hz u hu⟩

end
end Theory.KitaevCut.TailNegative
