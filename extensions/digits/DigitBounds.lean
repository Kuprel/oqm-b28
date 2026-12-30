import DigitCode

/-!
# Size bounds for checking a collection of small integer vectors
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products.Rays
open _root_.Theory.KitaevCut.Products Matrix Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}

set_option exponentiation.threshold 512

def smallMat (A : IMat n) : Bool :=
  every n (fun i => every n (fun j => decide (|A i j| ≤ 64)))

def Short (x : Vec n) := ∀ i, |x i| ≤ (2:ℤ)^50

theorem dot_bound (h : Fintype.card (Cube n) ≤ 32) {x y : Vec n} {u v : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : ∀ i, |x i| ≤ u) (hy : ∀ i, |y i| ≤ v) : |x ⬝ᵥ y| ≤ 32 * (u * v) := by
  refine (Finset.abs_sum_le_sum_abs (fun i => x i * y i) _).trans ?_
  calc
    _ ≤ ∑ _i : Cube n, u * v := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hx i) (hy i) (abs_nonneg _) hu
    _ = (Fintype.card (Cube n):ℤ) * (u*v) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h) (mul_nonneg hu hv)

theorem image_bound (h : Fintype.card (Cube n) ≤ 32) {A : IMat n} {x : Vec n}
    (ha : smallMat A = true) (hx : Short x) (i : Cube n) : |(A *ᵥ x) i| ≤ (2:ℤ)^61 := by
  have hi := (every_true _).mp ((every_true _).mp ha i)
  have hh : ∀ j, |A i j| ≤ (64:ℤ) := fun j => of_decide_eq_true (hi j)
  exact dot_bound (x := A i) (y := x) h (by norm_num) (by norm_num) hh hx

theorem pair_bound (h : Fintype.card (Cube n) ≤ 32) {A : IMat n} {x y : Vec n}
    (ha : smallMat A = true) (hx : Short x) (hy : Short y) :
    |x ⬝ᵥ (A *ᵥ y)| ≤ (2:ℤ)^116 :=
  dot_bound (x := x) (y := A *ᵥ y) h (by norm_num) (by norm_num) hx (image_bound h ha hy)

def budget (l : Terms m) : ℕ := l.foldr (fun p z => p.1 + z) 0

theorem blend_bound {r : Fin m → Vec n} (hr : ∀ i, Short (r i)) (l : Terms m)
    (x : Cube n) : |blend r l x| ≤ (budget l : ℤ) * 2^50 := by
  induction l with
  | nil => simp [blend,budget]
  | cons p l ih =>
    change |(p.1:ℤ) * r p.2 x + blend r l x| ≤ ((↑(p.1 + budget l) : ℤ) * 2^50)
    rw [Nat.cast_add,add_mul]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hr _ x) (by positivity)) ih

theorem diff_bound (h : Fintype.card (Cube n) ≤ 32) {A : IMat n} {x : Vec n}
    {r : Fin m → Vec n} (ha : smallMat A = true) (hx : Short x) (hr : ∀ i, Short (r i))
    (w : Witness m) (hq : w.1 ≤ 2^360) (hw : budget w.2 ≤ 2^360) (i : Cube n) :
    |((w.1:ℤ) • (A *ᵥ x) - blend r w.2) i| < (2:ℤ)^448 := by
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  apply lt_of_le_of_lt (abs_sub _ _)
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  have a : (w.1:ℤ) ≤ 2^360 := by exact_mod_cast hq
  have b : (budget w.2:ℤ) ≤ 2^360 := by exact_mod_cast hw
  calc
    _ ≤ 2^360 * (2:ℤ)^61 + 2^360 * (2:ℤ)^50 := by
      exact add_le_add (mul_le_mul a (image_bound h ha hx i) (abs_nonneg _) (by positivity))
        ((blend_bound hr w.2 i).trans (mul_le_mul_of_nonneg_right b (by positivity)))
    _ < _ := by norm_num

end
end Theory.KitaevCut.Products.Rays
