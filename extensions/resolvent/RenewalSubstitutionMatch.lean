import RenewalAcrossEnds

/-!
# A left substitution against a two-ended term

The disjoint part keeps the original middle. Terms in the other
order are absent when the middle was already closed. A last term
accounts for a strict crossing of the right column.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
variable {a : Basis I} {b : Basis J} {c : Basis K}
variable {u v : Series} {n : ℕ}

def changeSeed (a : Basis I) (c : Basis K) (i : I) :=
  c.reset (fun h => common a c (i,h))

omit [DecidableEq I] in
theorem changeSeed_stable (hc : c.Stable) (a : Basis I) (i : I) :
    (changeSeed a c i).Stable := hc

omit [DecidableEq I] in
theorem changeSeed_col (a : Basis I) (c : Basis K) (i : I) (h : K) :
    (changeSeed a c i).col true h = shiftRight a c i h := by
  rw [changeSeed,Basis.reset_col,shiftRight]

def subForm (L : Joint K J) (z : Bool) (a : Basis I) (b : Basis J) (c : Basis K)
    (i : I) (j : J) (h : K) (p q k u v : Series) :=
  segment z p q (k ⋆ᵣ shiftLeft a c i h) (b.col false j) u v +
  further z p q k (b.col false j) (shiftRight a c i h) u v +
  crossRead L z (changeSeed a c i) b h j p q k u v

set_option maxHeartbeats 600000 in
theorem left_substitution (ha : a.Stable) (hb : b.Stable) (hc : c.Stable)
    (hu : Stops n u) (hv : Stops n v) {L : Joint K J} (hL : Resolves (mixedStep c b) L)
    (z : Bool) (i : I) (j : J) (h : K) (p q k : Series) :
    pair 1 (inserted z p q (a.col true i) (b.col false j) u)
      (c.col true h ⋆ᵣ peel false k v) = subForm L z a b c i j h p q k u v := by
  have hx := (hu.middleOf p q).clip z
  have hy := hv.peeling false k
  have hr := cross_read (changeSeed_stable hc a i) hb hu hv (L := L) hL z h j p q k
  rw [changeSeed_col] at hr
  have h0 : shiftRight a c i h [] = common a c (i,h) := trim_col _ _ _
  rw [inserted,prefix_pair ha hc i h (hx.fast.cat (hb.margin false j)) hy.fast,
    pair_comm (_ ⋆ᵣ b.col false j) (shiftRight a c i h ⋆ᵣ _),
    meet (shiftRight_fast hc a i h) (hb.margin false j) hy hx,
    hr,match_left hv,match_right hv,subForm,← peel_further hu,h0]
  unfold middleOf
  ring

end
end Theory.KitaevCut.Renewal.Ends
