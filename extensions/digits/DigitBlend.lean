import DigitBounds

/-!
# A scalar test for a nonnegative combination
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products.Rays
open _root_.Theory.KitaevCut.Products Matrix Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}

set_option exponentiation.threshold 512

def combine (u : Fin m → ℤ) (l : Terms m) : ℤ :=
  l.foldr (fun p z => (p.1:ℤ) * u p.2 + z) 0

theorem code_blend {r : Fin m → Vec n} {u : Fin m → ℤ} (hu : ∀ i, u i = code (r i))
    (l : Terms m) : code (blend r l) = combine u l := by
  induction l with
  | nil =>
    have he : blend r [] = 0 := rfl
    rw [he,code_eq,dotProduct_zero]
    rfl
  | cons p l ih =>
    have he : blend r (p::l) = (p.1:ℤ) • r p.2 + blend r l := rfl
    rw [he,code_eq,dotProduct_add,dotProduct_smul,← code_eq,← code_eq,ih,← hu]
    rfl

def compact (x d : Vec n) (u : Fin m → ℤ) (w : Witness m) : Bool :=
  decide (0 < w.1) && decide (w.1 ≤ 2^360) && decide (budget w.2 ≤ 2^360) &&
    ((w.1:ℤ) * inner d x == combine u w.2)

theorem compact_true (h : Fintype.card (Cube n) ≤ 32) {A : IMat n} {x d : Vec n}
    {r : Fin m → Vec n} {u : Fin m → ℤ} (ha : smallMat A = true) (hx : Short x)
    (hr : ∀ i, Short (r i)) (hd : equal d (action Aᵀ (place n)) = true)
    (hu : ∀ i, u i = code (r i)) (w : Witness m) (e : compact x d u w = true) :
    represents r (A *ᵥ x) := by
  simp only [compact,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  rw [equal_true,action_eq,mulVec_transpose] at hd
  obtain ⟨⟨⟨hp,hq⟩,hw⟩,he⟩ := e
  obtain ⟨z,hz,hb⟩ := blend_coefficients r w.2
  refine ⟨w.1,by exact_mod_cast hp,z,hz,?_⟩
  rw [← hb,← sub_eq_zero]
  apply code_zero _ (diff_bound h ha hx hr w hq hw)
  rw [code_eq,dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_mulVec,← hd,
    ← inner_eq,← code_eq,code_blend hu,he,sub_self]

end
end Theory.KitaevCut.Products.Rays
