import TailNegativeSum

/-!
# Pass from an integer certificate to the actual root and kernel vector
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.TailNegative
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits Prefix
noncomputable section

variable {n j k i m c : ℕ} {p h a : ℤ} {t r x y : ℝ}

def ranges (w z : Cube n → ℤ) (x : Cube n) : Box := (w x-z x,w x+z x)

theorem enclosure {w y z : Cube n → ℤ} (hc : Cert p h a w y z)
    {u : Cube n → ℝ} (ht : 0 < t) (hr : (D t n).det = 0) (hu : Good (D t n) u 0) :
    Holds (p-h,p+h) (den*t) ∧
      ∃ r : ℝ, ∀ x, Holds (ranges w z x) ((r • u) x) := by
  have test0 := hc.check.uniform.test
  obtain ⟨s,_,he⟩ := test0.band ht hr hu
  constructor
  · have q := abs_lt.mp (test0.window.contains ht hr)
    simp only [Holds,Int.cast_sub,Int.cast_add]
    norm_num [den] at q ⊢
    constructor <;> linarith
  · refine ⟨s,fun x => ?_⟩
    have q := abs_le.mp (he x)
    simp only [Holds,ranges,Int.cast_sub,Int.cast_add,Pi.sub_apply,PackedCut.vec] at q ⊢
    constructor <;> linarith

theorem transfer {w y z : Cube n → ℤ} (hc : Cert p h a w y z) (hi : i < n)
    {u : Cube n → ℝ} (ht : 0 < t) (hr : (D t n).det = 0) (hu : Good (D t n) u 0)
    (f : Cube k → Cube n) (hn : test (p-h,p+h) (ranges w z) i f < 0) :
    1000 * ∑ j, u (f j) * (front t n i *ᵥ u) (f j) < -∑ j, u (f j)^2 := by
  obtain ⟨hb,r,he⟩ := enclosure hc ht hr hu
  exact negative hb hi he f hn

theorem blocks {W U V R : Cube c → ℕ}
    (hf : scalarTest k c p h a W U = true)
    (hg : ∀ i, blockTest k c p h a W V U R i = true) :
    Cert p h a (join k c W) (shifted k c 127 V) (join k c U) := by
  simp only [blockTest,Bool.and_eq_true] at hg
  have g := grid_of_inputs hf (fun i => (hg i).1.1.1.1.1.1)
  have box := g.bounds (fun i => (hg i).1.1.1.1.1.2)
  have s := g.slope_ok (b := 0) (by decide) (fun i => (hg i).1.1.1.1.2)
  have t := g.slope_ok (b := 1) (by decide) (fun i => (hg i).1.1.1.2)
  have r := g.error_ok (fun i => (hg i).1.1.2)
  have q := g.gap_ok (fun i => (hg i).1.2) (fun i => (hg i).2)
  exact ⟨g.toSizes,g.anchor,g.fixed,box.1,box.2,s,t,r,q⟩

end
end Theory.KitaevCut.TailNegative
