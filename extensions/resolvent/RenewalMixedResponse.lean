import RenewalMatchedSolve

/-!
# The mixed resolvent and the strict overlap

The empty contribution to the response matrix is exactly the identity.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {a : Basis I} {b : Basis J}

def mixedPair (a : Basis I) (b : Basis J) (y x : I × J) : ℝ :=
  pair 1 (a.response true y.1 x.1) (b.response false x.2 y.2)

omit [Fintype I] [Fintype J] in
theorem units_prod (x y : I × J) :
    (1 : Matrix I I ℝ) y.1 x.1 * (1 : Matrix J J ℝ) x.2 y.2 =
      (1 : Joint I J) x y := by
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,l⟩
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simp [Matrix.one_apply,hi,hj,Ne.symm,eq_comm]

theorem mixed_step (ha : a.Stable) (hb : b.Stable) (y : I × J) :
    mixedPair a b y = (fun x => (1 : Joint I J) x y) + mixedStep a b *ᵥ mixedPair a b y := by
  funext x
  rw [Pi.add_apply]
  unfold mixedPair mixedStep
  rw [pair_bits (ha.response_fast _ _ _) (hb.response_fast _ _ _),a.start,b.start,
    units_prod x y,a.bit_left,b.bit_right,a.bit_left,b.bit_right]
  exact congrArg (_ + ·) (matched_apply (ha.response_fast true y.1)
    (fun j => hb.response_fast false j y.2) (fun c => (a.trans c)ᵀ) b.trans x)

theorem mixed_entry {L : Joint I J} (ha : a.Stable) (hb : b.Stable)
    (hL : Resolves (mixedStep a b) L) (x y : I × J) :
    mixedPair a b y x = L x y := by
  rw [hL.solution (mixed_step ha hb y)]
  exact congrArg (fun M : Joint I J => M x y) (Matrix.mul_one L)

theorem coupling_entry {L : Joint I J} (ha : a.Stable) (hb : b.Stable)
    (hL : Resolves (mixedStep a b) L) (i : I) (j : J) (k : I) (l : J) :
    coupling a b i j k l = (L - 1) (k,j) (i,l) := by
  rw [coupling,strict,a.start,b.start,Matrix.sub_apply]
  exact congrArg₂ (· - ·) (mixed_entry ha hb hL (k,j) (i,l)) (units_prod (k,j) (i,l))

def finiteCross (L : Joint I J) (Y : Matrix I I ℝ) (U : Matrix J J ℝ) : Joint I J :=
  Matrix.of fun x y => ∑ z : I × J, Y y.1 z.1 * U x.2 z.2 *
    (L - 1) (x.1,z.2) (z.1,y.2)

theorem crossing_entry {L : Joint I J} (ha : a.Stable) (hb : b.Stable)
    (hL : Resolves (mixedStep a b) L) (Y : Matrix I I ℝ) (U : Matrix J J ℝ) :
    crossing a b Y U = finiteCross L Y U := by
  ext x y
  simp only [crossing,finiteCross,of_apply,coupling_entry ha hb hL]

end
end Theory.KitaevCut.Renewal.Ends
