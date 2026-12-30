import RenewalEdgeForms

/-!
# The multiplier pairing from four contributions

Combine the charge, the two finite lists of substitutions, and
the projection away from the empty word. The conjugated input is
the only word series that varies in this formula.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J K L A B : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable [Fintype A] [Fintype B] {l : A → Substitution} {h : B → Substitution}
variable {a : Basis I} {b : Basis J} {u : Series} {n : ℕ}
variable {T C : Joint I J} {s r : ℝ}

def tileRoot (a : Basis I) (b : Basis J) (u : Series) (k : PairIndex I J) :=
  a.col true k.2.1.1 [] * (middleOf (a.col true k.2.2.1) (b.col false k.2.2.2) u [] *
    b.col false k.2.1.2 [])

omit [DecidableEq I] [DecidableEq J] in
theorem tile_empty (a : Basis I) (b : Basis J) (u : Series) (k : PairIndex I J) :
    tile a b k u [] = tileRoot a b u k := by
  rw [tile,inserted,mul_nil,mul_nil,clip_at,tileRoot]

def edgeValue (x : Realization false l b K) (y : Realization true h a L)
    (T C : Joint I J) (u : Series) :=
  collectPairs T C (atEnds x y u u) - collectPairs T C (tileRoot a b u) * emptyRead l h u

def fullValue (x : Realization false l b K) (y : Realization true h a L)
    (T C : Joint I J) (e s : ℝ) (u : Series) :=
  collectPairs T C (outerCharge e s a b u) + edgeValue x y T C u

theorem edge_value (x : Realization false l b K) (y : Realization true h a L)
    (ha : a.Stable) (hb : b.Stable) (hu : Stops n u) (T C : Joint I J) :
    pair 1 (mask cutGate (tiles a b T C u)) (boundaryAct l h u) = edgeValue x y T C u := by
  have hh := boundary_fast x.good y.good hu
  rw [pair_cut (tiles_fast ha hb hu T C) hh,tile_pair ha hb hu _ _ hh,tiles_at,boundary_empty hu]
  simp only [tile_empty,boundary_pair x y ha hb hu hu,edgeValue]

theorem full_value (x : Realization false l b K) (y : Realization true h a L)
    (ha : a.Stable) (hb : b.Stable) (hp : a.Valid) (hu : Stops n u) (hs : Pure s u)
    (ht : Tᵀ = T) (ho : opposite a.tag T) (e : ℝ) (C : Joint I J) :
    pair 1 (mask cutGate (tiles a b T C u)) (plus e u + boundaryAct l h u) =
    fullValue x y T C e s u := by
  have hf := tiles_fast ha hb hu T C
  rw [pair_add hf.cut.finite (hu.plus e).fast.finite (boundary_fast x.good y.good hu).finite,
    edge_value x y ha hb hu,pair_cut hf (hu.plus e).fast,tile_pair ha hb hu T C (hu.plus e).fast,
    sum_charge hu hs hp ht ho]
  have hn : plus e u [] = 0 := by simp [plus]
  simp [hn,fullValue]

theorem full_pair (x : Realization false l b K) (y : Realization true h a L)
    (ha : a.Stable) (hb : b.Stable) (hp : a.Valid) (hu : Stops n u) (h0 : u [] = 0)
    (hs : Pure s u) (hr : r ≠ 0) (ht : Tᵀ = T) (ho : opposite a.tag T)
    (e : ℝ) (C : Joint I J) :
    pair r ((multiplier r (a.col true) (b.col false) T C).act u)
      (plus e u + (boundarySymbol r l h).act u) = fullValue x y T C e s (coord r u) := by
  have hh (f g : Series) : coord r (f+g) = coord r f + coord r g := by
    funext w
    simp [coord,_root_.mul_add]
  rw [← pair_coord,mult_output hu h0 hr,hh,coord_plus,boundary_output hu hr]
  exact full_value x y ha hb hp (weighted_stop hu r) (hs.weight r) ht ho e C

end
end Theory.KitaevCut.Renewal.Ends
