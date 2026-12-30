import RenewalMiddlePeeling

/-!
# Cutting a prefix past the opposite end

When the second replacement reaches beyond the middle, the remaining
contribution is a finite sum of products of center entries.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {a : Basis I} {b : Basis J}
variable {u v : Series} {n : ℕ}

def Basis.reset (a : Basis I) (x : I → ℝ) :=
  { a with initial := Matrix.of fun i _ => x i }

theorem Basis.reset_response (a : Basis I) (x : I → ℝ) (d : Bool) (i j : I) :
    (a.reset x).response d i j = a.response d i j := by
  have he (w : Word) : (a.reset x).advance w = a.advance w := by
    induction w with
    | nil => rfl
    | cons c w ih => rw [advance,advance,ih]; rfl
  funext w
  rw [response,response,he]

theorem Basis.reset_col (a : Basis I) (x : I → ℝ) (i : I) :
    (a.reset x).col true i = build (a.response true i) x := by
  rw [from_seed]
  simp only [build,reset_response]
  rfl

def centerRead (z : Bool) (p q c u : Series) :=
  if z then c [] * middleOf p q u [] else middleOf (p ⋆ᵣ c) q u []

theorem center_read (hu : Stops n u) (z : Bool) (p q c : Series) :
    along n (clip z (middleOf p q u)) c = centerRead z p q c u := by
  cases z
  · simp [centerRead,clip_false,middle_pair hu,middle_root hu,assoc]
  · rw [← along_one ((hu.middleOf _ _).clip true),clip_root,_root_.mul_comm]
    rfl

theorem center_read_right (hv : Stops n v) (k b : Series) :
    along n (peel false k v) b = middleOf k b v [] := by
  rw [middle_root hv,adjoint_left hv]

def crossRead (L : Joint I J) (z : Bool) (a : Basis I) (b : Basis J)
    (i : I) (j : J) (p q k u v : Series) :=
  ∑ h, ∑ l, (L-1) (h,j) (i,l) *
    (centerRead z p q (a.col true h) u * middleOf k (b.col false l) v [])

theorem cross_read (ha : a.Stable) (hb : b.Stable) (hu : Stops n u) (hv : Stops n v)
    {L : Joint I J} (hL : Resolves (mixedStep a b) L) (z : Bool) (i : I) (j : J)
    (p q k : Series) :
    strict (before n (clip z (middleOf p q u)) (a.col true i))
      (after n (peel false k v) (b.col false j)) =
    crossRead L z a b i j p q k u v := by
  rw [a.before_col,b.after_col,strict_both (ha.response_fast _ _) (hb.response_fast _ _)]
  simp only [crossRead,center_read hu,center_read_right hv]
  exact Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun l _ =>
    congrArg (· * _) (coupling_entry ha hb hL i j h l)))

end
end Theory.KitaevCut.Renewal.Ends
