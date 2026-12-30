import RenewalMixedInhomogeneous

/-!
# Pairing two split columns

There are two orders of the two cuts. The contribution from equal cuts
is present in both orders, so it is subtracted once.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {a : Basis I} {b : Basis J}

def bothSides (a : Basis I) (b : Basis J) (s t : I × J) (x : I × I) :=
  pair 1 (a.response true s.1 x.1 ⋆ᵣ b.col false s.2)
    (a.response true t.1 x.2 ⋆ᵣ b.col false t.2)

def bothSource (L : Joint I J) (D : J × J → ℝ) (s t : I × J) (x : I × I) :=
  (1 : Matrix I I ℝ) s.1 x.1 * firstSolve L D t.1 t.2 (x.2,s.2) +
  (1 : Matrix I I ℝ) t.1 x.2 * firstSolve L D s.1 s.2 (x.1,t.2) -
  (1 : Matrix I I ℝ) s.1 x.1 * (1 : Matrix I I ℝ) t.1 x.2 * D (s.2,t.2)

set_option maxHeartbeats 450000 in
theorem bothSides_step {L : Joint I J} (ha : a.Stable) (hb : b.Stable)
    (hL : Resolves (mixedStep a b) L) (s t : I × J) :
    bothSides a b s t = bothSource L (pairedCol b) s t + (plain a)ᵀ *ᵥ bothSides a b s t := by
  funext x
  rw [Pi.add_apply,bothSource,← oneSide_value ha hb hL,← oneSide_value ha hb hL,plain,
    ← matched_dual]
  unfold bothSides pairedCol oneSide
  rw [cross_step (ha.response_fast _ _ _) (hb.margin _ _) (hb.margin _ _)
    (ha.response_fast _ _ _),a.start,a.start,pair_comm (b.col false s.2)
    (a.response true _ _ ⋆ᵣ _),a.bit_left,a.bit_left,a.bit_left,a.bit_left,
    build_join,build_join,build_join,build_join,add_assoc]
  refine congrArg₂ (· + ·) rfl ?_
  exact matched_apply (fun k => (ha.response_fast true s.1 k).cat (hb.margin false s.2))
    (fun k => (ha.response_fast true t.1 k).cat (hb.margin false t.2))
    (fun c => (a.trans c)ᵀ) (fun c => (a.trans c)ᵀ) x

theorem bothSides_contract (ha : a.Stable) (hb : b.Stable) (s t : I × J) :
    pair 1 (a.col true s.1 ⋆ᵣ b.col false s.2) (a.col true t.1 ⋆ᵣ b.col false t.2) =
    seedPair a ⬝ᵥ bothSides a b s t := by
  rw [a.from_seed,a.from_seed,build_join,build_join,
    pair_builds (fun i => (ha.response_fast true s.1 i).cat (hb.margin false s.2))
      (fun i => (ha.response_fast true t.1 i).cat (hb.margin false t.2)),
    dotProduct,Fintype.sum_prod_type]
  rfl

end
end Theory.KitaevCut.Renewal.Ends
