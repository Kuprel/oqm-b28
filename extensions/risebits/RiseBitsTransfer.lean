import RiseBitsShape

/-!
# Use the certified cut root enclosure to establish the shape
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

namespace Theory.KitaevCut.RiseBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits CutDot
noncomputable section

variable {n j k i s r m l c : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

open Kink OneField ReflectCut BondMoment

variable {u v : V n} {q : ℝ}

variable {W Z : Cube c → ℕ} {z y : Cube (k+c) → ℤ}


def increasing (k c : ℕ) (W : Cube c → ℕ) : Prop :=
  ∀ j, 2*j+1 < k+c → sample k c W j + 5 ≤ sample k c W (j+1)

theorem from_cert (hl : 2 ≤ k+c) (hn : k+c ≤ 25) (hw : fit k c W)
    (hc : Cert p h a (join k c W) y (join k c Z)) (hz : fits k c Z = true)
    (hs : increasing k c W) : Shape (k+c) := by
  apply shape hl
  intro q ht hr u hu j hj
  obtain ⟨a,hp,he⟩ := hc.check.uniform.test.band ht hr hu
  exact unscale hp (increase hn hw hz he (by omega) (hs j hj))

theorem from_one {X Y U B : ℕ} (hl : 2 ≤ n) (hn : n ≤ 25)
    (h0 : passes n p h a X Y U B = true) (hz : fits n 0 (fun _ => U) = true)
    (hs : increasing n 0 (fun _ => X)) : Shape n := by
  have hc := cert_of_passes h0
  simp only [passes,Bool.and_eq_true] at h0
  have g := input_true h0.1.1.1.1.1.1
  exact from_cert (k := n) (c := 0) hl hn (fun _ => g.fst) hc hz hs

theorem from_blocks {V U R : Cube c → ℕ} (hl : 2 ≤ k+c) (hn : k+c ≤ 25)
    (hf : scalarTest k c p h a W U = true)
    (hg : ∀ i, blockTest k c p h a W V U R i = true)
    (hz : fits k c U = true) (hs : increasing k c W) : Shape (k+c) := by
  simp only [blockTest,Bool.and_eq_true] at hg
  have g := grid_of_inputs hf (fun i => (hg i).1.1.1.1.1.1)
  have box := g.bounds (fun i => (hg i).1.1.1.1.1.2)
  have s := g.slope_ok (b := 0) (by decide) (fun i => (hg i).1.1.1.1.2)
  have t := g.slope_ok (b := 1) (by decide) (fun i => (hg i).1.1.1.2)
  have r := g.error_ok (fun i => (hg i).1.1.2)
  have q := g.gap_ok (fun i => (hg i).1.2) (fun i => (hg i).2)
  have hc : Cert p h a (join k c W) (shifted k c 127 V) (join k c U) :=
    ⟨g.toSizes,g.anchor,g.fixed,box.1,box.2,s,t,r,q⟩
  exact from_cert hl hn g.fst hc hz hs

end
end Theory.KitaevCut.RiseBits
