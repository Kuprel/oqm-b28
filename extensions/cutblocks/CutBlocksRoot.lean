import CutBlocksEquality

/-!
# From all the block checks to one positive root
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

set_option exponentiation.threshold 512

variable {c : ℕ} {W V U R : Cube c → ℕ}

def gapTest (k c : ℕ) (p h : ℤ) (R : Cube c → ℕ) (i : Cube c) : Bool :=
  ok k ((corrected k c 236 R p den i - spread k (limit (k+c) h + 1)) + bonus c i)

theorem Grid.gap_ok (hc : Grid k c p h a W V U R)
    (hf : ∀ i, midTest k c p U R i = true) (hg : ∀ i, gapTest k c p h R i = true) :
    ∀ x, x ≠ vac (k+c) → limit (k+c) h < mix p den (mix p den (join k c U)) x := by
  have hr := blocks_bounded (by decide) hc.aux
  have H := hc.limit_bound
  have g : ∀ x, 0 ≤ (mix p den (mix p den (join k c U)) x - (limit (k+c) h+1)) +
      extra (k+c) x := by
    unfold gapTest at hg
    refine ok_at ?_ _ ?_ hg
    · intro x
      have u := abs_le.mp (hc.twice (join_tiny hc.trd) x)
      have v : 0 ≤ extra (k+c) x ∧ extra (k+c) x ≤ (2:ℤ)^342 := by
        unfold extra;split <;> decide
      dsimp only;rw [abs_le];omega
    · intro i
      rw [ev_add,ev_sub,ev_bonus,ev_spread,hc.mid_eq hf,eval_corrected hr (by decide)]
  intro x hx
  have H := g x
  rw [extra,ite_eq_right hx] at H
  omega

def blockTest (k c : ℕ) (p h a : ℤ) (W V U R : Cube c → ℕ) (i : Cube c) : Bool :=
  digits k (W i) (V i) (U i) (R i) && roomTest k c a (W i) (U i) &&
    endpoint k c a 0 W V i && endpoint k c a 1 W V i &&
    errorTest k c p h a W i && midTest k c p U R i && gapTest k c p h R i

theorem of_blocks (hs : scalarTest k c p h a W U = true)
    (hg : ∀ i, blockTest k c p h a W V U R i = true) : Enclosed (k+c) p h := by
  simp only [blockTest,Bool.and_eq_true] at hg
  have g := grid_of_inputs hs (fun i => (hg i).1.1.1.1.1.1)
  have box := g.bounds (fun i => (hg i).1.1.1.1.1.2)
  have s := g.slope_ok (b := 0) (by decide) (fun i => (hg i).1.1.1.1.2)
  have t := g.slope_ok (b := 1) (by decide) (fun i => (hg i).1.1.1.2)
  have r := g.error_ok (fun i => (hg i).1.1.2)
  have q := g.gap_ok (fun i => (hg i).1.2) (fun i => (hg i).2)
  have cert : Cert p h a (join k c W) (shifted k c 127 V) (join k c U) :=
    ⟨g.toSizes,g.anchor,g.fixed,box.1,box.2,s,t,r,q⟩
  exact cert.check.result

theorem all_step (P : Cube (c+1) → Prop) (hl : ∀ i : Cube c, P (Sum.inl i))
    (hr : ∀ i : Cube c, P (Sum.inr i)) : ∀ i, P i := by
  intro i
  cases i with
  | inl i => exact hl i
  | inr i => exact hr i

theorem all_last (P : Cube 0 → Prop) (h : P ()) : ∀ i, P i := by
  intro i;cases i;exact h


end
end Theory.KitaevCut.CutBits
