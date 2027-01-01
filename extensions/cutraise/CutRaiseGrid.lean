import CutRaiseLimit

/-!
# Using the block checks to bound one coordinate
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.Raising
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization PackedCut Barrier CutBits
noncomputable section

variable {n k c : ℕ} {u v : Cube n → ℝ} {s t a b : ℝ}
variable {w y z : Cube n → ℤ} {p h m : ℤ}

variable {W V U R : Cube c → ℕ}

theorem certificate (hs : scalarTest k c p h m W U = true)
    (hg : ∀ i, blockTest k c p h m W V U R i = true) :
    Cert p h m (join k c W) (shifted k c 127 V) (join k c U) := by
  simp only [blockTest,Bool.and_eq_true] at hg
  have g := grid_of_inputs hs (fun i => (hg i).1.1.1.1.1.1)
  have box := g.bounds (fun i => (hg i).1.1.1.1.1.2)
  have s := g.slope_ok (b := 0) (by decide) (fun i => (hg i).1.1.1.1.2)
  have t := g.slope_ok (b := 1) (by decide) (fun i => (hg i).1.1.1.2)
  have r := g.error_ok (fun i => (hg i).1.1.2)
  have q := g.gap_ok (fun i => (hg i).1.2) (fun i => (hg i).2)
  exact ⟨g.toSizes,g.anchor,g.fixed,box.1,box.2,s,t,r,q⟩

/-- Sign failure at the unique root, even with slack in the component test. -/
def Failure (n : ℕ) (j : Cube n) : Prop :=
  (∀ t : ℝ, 0 < t → (D t n).det = 0 → ∀ v, Good (D t n) v 0 →
    10000 * (op n *ᵥ v) j + 569 * v j < 0 ∧ ¬ Floor v (569/10000)) ∧
  ∃ t : ℝ, 0 < t ∧ (D t n).det = 0 ∧
    ∃ v, Good (D t n) v 0 ∧ 0 < v ⬝ᵥ (direction n *ᵥ v) ∧ ¬ Floor v 0

theorem failure (hc : Cert p h m w y z) (j : Cube n) (hb : test w z j < 0) :
    Failure n j := by
  constructor
  · intro t ht hr v hv
    have hn := root_negative hc hb ht hr hv
    refine ⟨hn,?_⟩
    intro he
    linarith only [hn,he j]
  obtain ⟨ht,hr⟩ := (firstRoot_least n).1
  obtain ⟨v,hv⟩ := root_witness ht hr
  refine ⟨firstRoot n,ht,hr,v,hv,hc.check.result.2.2 _ ht hr v hv,?_⟩
  intro he
  have hp := hv.pos (site ht _).neg (site ht _).conn j
  linarith only [root_negative hc hb ht hr hv,he j,hp]

theorem block_failure (hs : scalarTest k c p h m W U = true)
    (hg : ∀ i, blockTest k c p h m W V U R i = true)
    (j : Cube (k+c)) (hb : test (join k c W) (join k c U) j < 0) :
    Failure (k+c) j :=
  failure (certificate hs hg) j hb

end
end Theory.KitaevCut.Raising
