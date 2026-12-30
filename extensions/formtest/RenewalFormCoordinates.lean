import RenewalFormCompression

/-!
# A finite coordinate frame for the two end lists

Extra columns may be included for intermediate factorizations.
Only purity and the displayed expansions are used.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Polynomial
open Matrix Galerkin Transfer
noncomputable section

structure Coordinates (I J : Type) where
  p : I → Series
  q : J → Series
  σ : I → ℝ
  τ : J → ℝ
  left : Series → I → ℝ
  right : Series → J → ℝ
  first (i : I) : Pure (σ i) (p i)
  second (j : J) : Pure (τ j) (q j)

namespace Coordinates
variable {I J : Type} [Fintype I] [Fintype J]
variable {n : ℕ} {u : Series} {s : ℝ}

def Encoded (C : Coordinates I J) (k : Column) : Prop :=
  k.1 = build C.p (C.left k.1) ∧ k.2 = build C.q (C.right k.2)

def entry (C : Coordinates I J) (k : Column) (t : I × J) :=
  C.left k.1 t.1 * C.right k.2 t.2

def data (C : Coordinates I J) (u : Series) (w : Word) (t : I × J) :=
  middleOf (C.p t.1) (C.q t.2) u w

theorem expanded_middle (hu : Stops n u) (C : Coordinates I J)
    (v : I → ℝ) (x : J → ℝ) (w : Word) :
    middleOf (build C.p v) (build C.q x) u w =
    ∑ i, ∑ j, v i * x j * middleOf (C.p i) (C.q j) u w := by
  rw [middle_read hu,build]
  change along n u (joinRight (letter w ⋆ᵣ build C.q x) _) = _
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,smul_eq_mul]
  change v i * along n u (joinLeft (C.p i) (joinLeft (letter w) (build C.q x))) = _
  rw [build,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,map_smul,smul_eq_mul,middle_read hu,_root_.mul_assoc]
  rfl

theorem read_frame (hu : Stops n u) {C : Coordinates I J} {k : Column} (hk : C.Encoded k)
    (w : Word) : readOpen u w k = C.entry k ⬝ᵥ C.data u w := by
  rw [readOpen,hk.1,hk.2,expanded_middle hu C,dotProduct,Fintype.sum_prod_type]
  rfl

omit [Fintype I] [Fintype J] in
theorem sector_data (hu : Stops n u) (hs : Pure s u) (C : Coordinates I J)
    (w : Word) (t : I × J) (ht : C.data u w t ≠ 0) : C.σ t.1 * C.τ t.2 = s * sign w := by
  apply sector C.first C.second hs n w t.1 t.2
  rw [data,middle_read hu] at ht
  exact ht

end Coordinates

end
end Theory.KitaevCut.Renewal.Ends.Polynomial
