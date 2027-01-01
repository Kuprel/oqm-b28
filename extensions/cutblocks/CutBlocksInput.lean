import CutBlocksBias

/-!
# Separate range checks for each input block
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

set_option exponentiation.threshold 512

variable {c : ℕ} {W V U R : Cube c → ℕ}

def scalarTest (k c : ℕ) (p h a : ℤ) (W U : Cube c → ℕ) : Bool :=
  decide (k+c ≤ 30 ∧ 0 < h ∧ h ≤ p ∧ p+h ≤ den ∧ 0 < a ∧ a ≤ cap) &&
  decide (0 < dig width (W (vac c)) 0 ∧ dig width (U (vac c)) 0 = 0)

def digits (k X Y Z J : ℕ) : Bool :=
  small width 112 (2^k) X && small width 127 (2^k) Y &&
  small width 112 (2^k) Z && small width 236 (2^k) J

structure Grid (k c : ℕ) (p h a : ℤ) (W V U R : Cube c → ℕ) : Prop extends Sizes (k+c) p h a where
  anchor : 0 < join k c W (vac (k+c))
  fixed : join k c U (vac (k+c)) = 0
  fst : ∀ i, small width 112 (2^k) (W i) = true
  snd : ∀ i, small width 127 (2^k) (V i) = true
  trd : ∀ i, small width 112 (2^k) (U i) = true
  aux : ∀ i, small width 236 (2^k) (R i) = true

theorem grid_of_inputs (hs : scalarTest k c p h a W U = true)
    (hg : ∀ i, digits k (W i) (V i) (U i) (R i) = true) : Grid k c p h a W V U R := by
  simp only [scalarTest,Bool.and_eq_true,decide_eq_true_eq] at hs
  simp only [digits,Bool.and_eq_true] at hg
  obtain ⟨⟨hn,hh,hl,hu,ha,hc⟩,⟨hi,hj⟩⟩ := hs
  refine ⟨⟨hn,hh,hl,hu,ha,hc⟩,?_,?_,fun i => (hg i).1.1.1,fun i => (hg i).1.1.2,
    fun i => (hg i).1.2,fun i => (hg i).2⟩
  · rw [← link_vac,join_link,raw,index_zero];exact_mod_cast hi
  · rw [← link_vac,join_link,raw,index_zero,hj,Nat.cast_zero]

theorem blocks_bounded (hr : 2*2^r < 2^width)
    (hw : ∀ i, small width r (2^k) (W i) = true) : Bounded k c W :=
  fun i => (small_true hr (hw i)).1

theorem join_bound (hw : ∀ i, small width 112 (2^k) (W i) = true) (x : Cube (k+c)) :
    0 ≤ join k c W x ∧ join k c W x < 2*(2:ℤ)^112 := by
  obtain ⟨i,j,rfl⟩ := link_onto k c x
  rw [join_link]
  exact raw_bound (by decide) (hw i) j

theorem join_tiny (hw : ∀ i, small width 112 (2^k) (W i) = true) : tiny (join k c W) := by
  intro x
  obtain ⟨i,j,rfl⟩ := link_onto k c x
  rw [join_link]
  exact raw_tiny (hw i) j

theorem shifted_bound (hr : 2*2^r < 2^width)
    (hw : ∀ i, small width r (2^k) (W i) = true) (x : Cube (k+c)) :
    |shifted k c r W x| ≤ (2:ℤ)^r := by
  obtain ⟨i,j,rfl⟩ := link_onto k c x
  rw [shifted_link]
  exact bias_bound hr (hw i) j


end
end Theory.KitaevCut.CutBits
