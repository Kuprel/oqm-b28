import Kitaev.Cut.Link

/-!
# Joining two signed charges

For two pieces with m and n free bits, take the interface bit to be the
parity of the left piece including its final spin. The coordinate change
is a permutation. Flipping a spin on the left flips this bit, whereas the
charge on the right picks up its sign. This gives the two anticommuting
matrices X and Z in the join formula.
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Join
open Matrix
open scoped Kronecker
noncomputable section

abbrev Mat (m : ℕ) := Matrix (Cube m) (Cube m) ℝ
abbrev Bit := Matrix Bool Bool ℝ
def X : Bit := fun i j => if i = j then 0 else 1
def Z : Bit := fun i j => if i = j then (if i then -1 else 1) else 0

theorem X_sq : X * X = 1 := by
  ext i j; cases i <;> cases j <;> norm_num [Matrix.mul_apply, Fintype.sum_bool, X, Matrix.one_apply]
theorem Z_sq : Z * Z = 1 := by
  ext i j; cases i <;> cases j <;> norm_num [Matrix.mul_apply, Fintype.sum_bool, Z, Matrix.one_apply]
theorem ZX : Z * X = -(X * Z) := by
  ext i j; cases i <;> cases j <;> norm_num [Matrix.mul_apply, Fintype.sum_bool, Z, X]
theorem X_tr : Xᵀ = X := by ext i j; simp [X, eq_comm]
theorem Z_tr : Zᵀ = Z := by ext i j; cases i <;> cases j <;> simp [Z]

def flip (n : ℕ) : Bool × Cube n ≃ Bool × Cube n :=
  Equiv.prodCongr (⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩ : Bool ≃ Bool) (Equiv.refl _)

def pack (n : ℕ) : (m : ℕ) → Cube m × Bool × Cube n ≃ Cube (n+1+m)
  | 0 => {
      toFun := fun | (_, false, y) => Sum.inl y | (_, true, y) => Sum.inr y
      invFun := fun | Sum.inl y => ((), false, y) | Sum.inr y => ((), true, y)
      left_inv := by rintro ⟨⟨⟩, _|_, _⟩ <;> rfl
      right_inv := by rintro (_|_) <;> rfl }
  | m+1 => (Equiv.sumProdDistrib _ _ _).trans
      (Equiv.sumCongr (pack n m) ((Equiv.prodCongr (Equiv.refl _) (flip n)).trans (pack n m)))

variable {m n : ℕ}

theorem pack_inl (x : Cube m) (i : Bool) (y : Cube n) :
    pack n (m+1) (Sum.inl x, i, y) = Sum.inl (pack n m (x,i,y)) := rfl
theorem pack_inr (x : Cube m) (i : Bool) (y : Cube n) :
    pack n (m+1) (Sum.inr x, i, y) = Sum.inr (pack n m (x,!i,y)) := rfl

def box (A : Mat m) (S : Bit) (B : Mat n) : Mat (n+1+m) :=
  (A ⊗ₖ (S ⊗ₖ B)).submatrix (pack n m).symm (pack n m).symm

theorem box_at (A : Mat m) (S : Bit) (B : Mat n) (x x' : Cube m) (i j : Bool) (y y' : Cube n) :
    box A S B (pack n m (x,i,y)) (pack n m (x',j,y')) = A x x' * (S i j * B y y') := by
  rw [box, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl

theorem box_mul (A C : Mat m) (S R : Bit) (B E : Mat n) :
    box A S B * box C R E = box (A*C) (S*R) (B*E) := by
  unfold box
  rw [submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul]

theorem box_one : box (1 : Mat m) 1 (1 : Mat n) = 1 := by
  rw [box, one_kronecker_one, one_kronecker_one, submatrix_one_equiv]

theorem box_tr (A : Mat m) (S : Bit) (B : Mat n) :
    (box A S B)ᵀ = box Aᵀ Sᵀ Bᵀ := rfl

theorem one_at (x x' : Cube m) (i j : Bool) (y y' : Cube n) :
    (1 : Mat (n+1+m)) (pack n m (x,i,y)) (pack n m (x',j,y')) =
      (1 : Mat m) x x' * ((1 : Bit) i j * (1 : Mat n) y y') := by
  rw [← box_one, box_at]

private theorem t_at (x x' : Cube m) (i j : Bool) (y y' : Cube n) :
    T (n+1+m) (pack n m (x,i,y)) (pack n m (x',j,y')) =
      T m x x' * (X i j * (1 : Mat n) y y') := by
  cases m with
  | zero =>
    have h : x = x' := Subsingleton.elim (α := Unit) x x'
    subst x'; cases i <;> cases j <;>
      simp [pack, T, X, Matrix.one_apply]
  | succ m =>
    rcases x with x|x <;> rcases x' with x'|x' <;>
      simp only [pack_inl, pack_inr, T,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂] <;>
      cases i <;> cases j <;> simp [X, Matrix.one_apply] <;> by_cases heq : x = x' <;> simp_all

private theorem delta (x x' : Cube m ⊕ Cube m) :
    (1 : Mat (m+1)) x x' = if x = x' then 1 else 0 := Matrix.one_apply

private theorem l_at (x x' : Cube m) (i j : Bool) (y y' : Cube n) :
    L (n+1+m) (pack n m (x,i,y)) (pack n m (x',j,y')) =
      (1 : Mat m) x x' * (Z i j * L n y y') := by
  induction m generalizing i j with
  | zero =>
    have h : x = x' := Subsingleton.elim (α := Unit) x x'
    subst x'; cases i <;> cases j <;>
      simp [pack, L, Z]
  | succ m ih =>
    erw [delta (m := m) x x']
    rcases x with x|x <;> rcases x' with x'|x' <;>
      simp only [pack_inl, pack_inr, L,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.neg_apply] <;>
      (try erw [ih]) <;>
      cases i <;> cases j <;> simp [Z, Matrix.one_apply]

private theorem d_at (e : ℝ) (x x' : Cube m) (i j : Bool) (y y' : Cube n) :
    D e (n+1+m) (pack n m (x,i,y)) (pack n m (x',j,y')) =
      (D e m + L m) x x' * (X i j * (1 : Mat n) y y') +
      (1 : Mat m) x x' * (Z i j * (D e n + T n) y y') -
      L m x x' * ((1 : Bit) i j * T n y y') := by
  induction m generalizing i j with
  | zero =>
    have h : x = x' := Subsingleton.elim (α := Unit) x x'
    subst x'; cases i <;> cases j <;>
      simp [pack, D, P, L, X, Z, Matrix.one_apply]
    ring
  | succ m ih =>
    rw [Matrix.add_apply]
    erw [delta (m := m) x x']
    rcases x with x|x <;> rcases x' with x'|x' <;>
      simp only [pack_inl, pack_inr, D, P, L,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] <;>
      (try erw [ih]) <;> (try erw [t_at]) <;>
      cases i <;> cases j <;> simp [X, Z, Matrix.one_apply] <;>
      split_ifs <;> first | ring1 | grind

theorem t_join (m n : ℕ) : T (n+1+m) = box (T m) X (1 : Mat n) := by
  ext a b
  obtain ⟨⟨x,i,y⟩,rfl⟩ := (pack n m).surjective a
  obtain ⟨⟨x',j,y'⟩,rfl⟩ := (pack n m).surjective b
  rw [box_at, t_at]

theorem l_join (m n : ℕ) : L (n+1+m) = box (1 : Mat m) Z (L n) := by
  ext a b
  obtain ⟨⟨x,i,y⟩,rfl⟩ := (pack n m).surjective a
  obtain ⟨⟨x',j,y'⟩,rfl⟩ := (pack n m).surjective b
  rw [box_at, l_at]

theorem d_join (e : ℝ) (m n : ℕ) : D e (n+1+m) =
    box (D e m + L m) X (1 : Mat n) + box (1 : Mat m) Z (D e n + T n) -
      box (L m) 1 (T n) := by
  ext a b
  obtain ⟨⟨x,i,y⟩,rfl⟩ := (pack n m).surjective a
  obtain ⟨⟨x',j,y'⟩,rfl⟩ := (pack n m).surjective b
  rw [Matrix.sub_apply, Matrix.add_apply, box_at, box_at, box_at, d_at]

end
end Theory.KitaevCut.Join
