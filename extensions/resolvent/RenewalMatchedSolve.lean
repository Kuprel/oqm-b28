import RenewalResponseBit

/-!
# Finite linear systems for the matched responses

The size of each system is the product of the two dimensions. A supplied
left inverse determines the unique solution of any inhomogeneous recurrence.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def Resolves [DecidableEq I] (A L : Matrix I I ℝ) : Prop := L * (1 - A) = 1

theorem Resolves.solution [DecidableEq I] {A L : Matrix I I ℝ} {y f : I → ℝ}
    (h : Resolves A L) (he : y = f + A *ᵥ y) : y = L *ᵥ f := by
  have h1 : (1 - A) *ᵥ y = f := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec]
    exact sub_eq_iff_eq_add.mpr he
  have h2 : L * (1 - A) = 1 := h
  rw [← h1, Matrix.mulVec_mulVec,h2,Matrix.one_mulVec]

def seedPair (a : Basis I) : I × I → ℝ := fun z => a.seed z.1 * a.seed z.2

def pairedCol (a : Basis I) : I × I → ℝ :=
  fun z => pair 1 (a.col false z.1) (a.col false z.2)

def plain (a : Basis I) := matched a.trans a.trans

def mixedStep (a : Basis I) (b : Basis J) := matched (fun c => (a.trans c)ᵀ) b.trans

variable {a : Basis I} {b : Basis J}

theorem pairedCol_step [DecidableEq I] (ha : a.Stable) :
    pairedCol a = seedPair a + plain a *ᵥ pairedCol a := by
  funext x
  rw [Pi.add_apply]
  unfold pairedCol seedPair plain
  rw [pair_bits (ha.margin false _) (ha.margin false _),a.col_empty,a.col_empty,
    a.col_bit,a.col_bit,a.col_bit,a.col_bit,matched_apply (ha.margin false)
    (ha.margin false) a.trans a.trans x]

theorem pairedCol_solution [DecidableEq I] {L : Joint I I}
    (ha : a.Stable) (hL : Resolves (plain a) L) :
    pairedCol a = L *ᵥ seedPair a := hL.solution (pairedCol_step ha)

theorem dual_eval (M : Matrix I I ℝ) {p x f y : I → ℝ}
    (hp : p = x + M *ᵥ p) (hy : y = f + Mᵀ *ᵥ y) : x ⬝ᵥ y = p ⬝ᵥ f := by
  have hx : x = p - M *ᵥ p := (sub_eq_iff_eq_add.mpr hp).symm
  have hf : f = y - Mᵀ *ᵥ y := (sub_eq_iff_eq_add.mpr hy).symm
  rw [hx,hf,sub_dotProduct,dotProduct_sub,dotProduct_mulVec,vecMul_transpose]

end
end Theory.KitaevCut.Renewal.Ends
