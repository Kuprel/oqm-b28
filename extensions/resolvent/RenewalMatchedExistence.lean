import RenewalFiniteOverlap

/-!
# Stability gives inverses of the finite systems

The columns of the inverse are correlations of responses. Thus no
invertibility criterion is needed in addition to the decay proof.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {a : Basis I} {b : Basis J}

theorem resolves_of_columns {M : Matrix I I ℝ} (f : I → I → ℝ)
    (hf : ∀ y, f y = (fun x => (1 : Matrix I I ℝ) x y) + M *ᵥ f y) :
    Resolves M (Matrix.of fun x y => f y x) := by
  apply mul_eq_one_comm.mpr
  ext x y
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply]
  exact sub_eq_iff_eq_add.mpr (congrFun (hf y) x)

theorem Resolves.unique {M F H : Matrix I I ℝ} (hf : Resolves M F) (hh : Resolves M H) :
    F = H := by
  have h1 : (1-M) * H = 1 := mul_eq_one_comm.mp hh
  calc
    F = F * ((1-M) * H) := by rw [h1,Matrix.mul_one]
    _ = H := by rw [← Matrix.mul_assoc,show F * (1-M) = 1 from hf,Matrix.one_mul]

def samePair (a : Basis I) (b : Basis J) (y x : I × J) : ℝ :=
  pair 1 (a.response false x.1 y.1) (b.response false x.2 y.2)

omit [Fintype I] [Fintype J] in
theorem same_units (x y : I × J) :
    (1 : Matrix I I ℝ) x.1 y.1 * (1 : Matrix J J ℝ) x.2 y.2 =
      (1 : Joint I J) x y := by
  rw [← units_prod]
  simp only [Matrix.one_apply,eq_comm]

theorem same_step (ha : a.Stable) (hb : b.Stable) (y : I × J) :
    samePair a b y = (fun x => (1 : Joint I J) x y) +
      matched a.trans b.trans *ᵥ samePair a b y := by
  funext x
  rw [Pi.add_apply]
  unfold samePair
  rw [pair_bits (ha.response_fast _ _ _) (hb.response_fast _ _ _),a.start,b.start,
    same_units x y,a.bit_right,b.bit_right,a.bit_right,b.bit_right]
  exact congrArg (_ + ·) (matched_apply (fun i => ha.response_fast false i y.1)
    (fun j => hb.response_fast false j y.2) a.trans b.trans x)

def sameInverse (a : Basis I) (b : Basis J) : Joint I J := Matrix.of fun x y => samePair a b y x

theorem same_resolves (ha : a.Stable) (hb : b.Stable) :
    Resolves (matched a.trans b.trans) (sameInverse a b) :=
  resolves_of_columns _ (same_step ha hb)

def mixedInverse (a : Basis I) (b : Basis J) : Joint I J := Matrix.of fun x y => mixedPair a b y x

theorem mixed_resolves (ha : a.Stable) (hb : b.Stable) :
    Resolves (mixedStep a b) (mixedInverse a b) :=
  resolves_of_columns _ (mixed_step ha hb)

def canonical (ha : a.Stable) (hb : b.Stable) : Resolutions a b :=
  ⟨sameInverse a a,sameInverse b b,mixedInverse a b,same_resolves ha ha,
    same_resolves hb hb,mixed_resolves ha hb⟩

end
end Theory.KitaevCut.Renewal.Ends
