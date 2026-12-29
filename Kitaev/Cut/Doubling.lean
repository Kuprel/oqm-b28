import Kitaev.Cut.Dual

/-!
# Doubling a finite sign witness

A positive ground eigenvalue s supplies a rank-one matrix W. After a
doubling W becomes the sum of its two anticommuting copies. We keep the
boundary errors as a sum of two matrices, one entrywise nonnegative in
the original coordinates and the other in the reflected coordinates.
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Join
open Matrix
noncomputable section
variable {m n : ℕ} {e s c : ℝ}

def br (M N : Mat m) := M*N + N*M

def twice (W : Mat m) : Mat (m+1+m) :=
  box W X (1 : Mat m) + box (1 : Mat m) Z W

def copies (R : Mat m) : Mat (m+1+m) :=
  box R 1 (1 : Mat m) + box (1 : Mat m) 1 R

def cost (V : Mat m) : Mat (m+1+m) :=
  box (1 : Mat m) 1 V - box (L m) Z V

def cost' (V : Mat m) : Mat (m+1+m) :=
  box V 1 (1 : Mat m) - box V X (T m)

theorem box_neg (A : Mat m) (U : Bit) (B : Mat n) :
    box A (-U) B = -box A U B := by
  ext x y
  obtain ⟨⟨_,_,_⟩,rfl⟩ := (pack n m).surjective x
  obtain ⟨⟨_,_,_⟩,rfl⟩ := (pack n m).surjective y
  rw [Matrix.neg_apply, box_at, box_at, Matrix.neg_apply]; ring

theorem box_add (A C : Mat m) (U : Bit) (B : Mat n) :
    box (A+C) U B = box A U B + box C U B := by
  ext x y
  obtain ⟨⟨_,_,_⟩,rfl⟩ := (pack n m).surjective x
  obtain ⟨⟨_,_,_⟩,rfl⟩ := (pack n m).surjective y
  rw [Matrix.add_apply, box_at, box_at, box_at, Matrix.add_apply]; ring

theorem box_add' (A : Mat m) (U : Bit) (B C : Mat n) :
    box A U (B+C) = box A U B + box A U C := by
  ext x y
  obtain ⟨⟨_,_,_⟩,rfl⟩ := (pack n m).surjective x
  obtain ⟨⟨_,_,_⟩,rfl⟩ := (pack n m).surjective y
  rw [Matrix.add_apply, box_at, box_at, box_at, Matrix.add_apply]; ring

theorem copies_add (A B : Mat m) : copies (A+B) = copies A + copies B := by
  rw [copies, box_add, box_add', copies, copies]
  abel

theorem copies_smul (t : ℝ) (A : Mat m) : copies (t • A) = t • copies A := by
  ext x y
  obtain ⟨⟨_,_,_⟩,rfl⟩ := (pack m m).surjective x
  obtain ⟨⟨_,_,_⟩,rfl⟩ := (pack m m).surjective y
  simp only [copies, Matrix.add_apply, box_at, Matrix.smul_apply, smul_eq_mul]
  ring

theorem twice_sq (W : Mat m) : twice W * twice W = copies (W*W) := by
  simp only [twice, copies, add_mul, mul_add, box_mul, X_sq, Z_sq, ZX, box_neg, one_mul, mul_one]
  abel

theorem twice_left (W : Mat m) :
    br (T (m+1+m)) (twice W) = box (br (T m) W) 1 (1 : Mat m) := by
  rw [t_join m m]
  simp only [twice, br, add_mul, mul_add, box_mul, X_sq, ZX, box_neg, one_mul, mul_one, box_add]
  abel

theorem twice_charge (e : ℝ) (W : Mat m) :
    br (D e (m+1+m)) (twice W) = copies (br (D e m) W) +
      cost (br (T m) W) + cost' (br (L m) W) := by
  rw [d_join e m m]
  simp only [br, copies, twice, cost, cost', add_mul, mul_add, sub_mul, mul_sub, box_mul,
    X_sq, Z_sq, ZX, one_mul, mul_one, box_neg, box_add, box_add']
  abel

theorem NN.tensor {A : Mat m} {B : Mat n} (h : NN A) (k : NN B) :
    NN (box A 1 B) := by
  intro x b
  obtain ⟨⟨x,i,y⟩,rfl⟩ := (pack n m).surjective x
  obtain ⟨⟨x',j,y'⟩,rfl⟩ := (pack n m).surjective b
  rw [box_at]
  refine mul_nonneg (h _ _) (mul_nonneg ?_ (k _ _))
  simp [Matrix.one_apply]; split <;> norm_num

theorem nn_one (m : ℕ) : NN (1 : Mat m) := by
  intro x y
  rw [Matrix.one_apply]; split <;> norm_num

theorem NN.copies {M : Mat m} (h : NN M) : NN (Join.copies M) :=
  (h.tensor (nn_one m)).add ((nn_one m).tensor h)

private theorem l_contraction (m : ℕ) (x y : Cube m) :
    |L m x y| ≤ (1 : Mat m) x y := by
  induction m with
  | zero =>
    have : x = y := Subsingleton.elim (α := Unit) x y
    subst y; simp [L]
  | succ m ih =>
    have delta (a b : Cube m ⊕ Cube m) :
        (1 : Mat (m+1)) a b = if a = b then 1 else 0 := Matrix.one_apply
    erw [delta x y]
    rcases x with x|x <;> rcases y with y|y <;> simp only [L, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
      Matrix.neg_apply, abs_neg, abs_zero]
    all_goals simp
    all_goals simpa only [Matrix.one_apply] using ih x y

theorem NN.cost {M : Mat m} (h : NN M) : NN (Join.cost M) := by
  intro a b
  obtain ⟨⟨x,i,y⟩,rfl⟩ := (pack m m).surjective a
  obtain ⟨⟨x',j,y'⟩,rfl⟩ := (pack m m).surjective b
  rw [Join.cost, Matrix.sub_apply, box_at, box_at, ← mul_assoc, ← mul_assoc,
    ← sub_mul]
  apply mul_nonneg _ (h _ _)
  have hl := abs_le.mp (l_contraction m x x')
  simp only [Matrix.one_apply] at hl
  cases i <;> cases j <;> simp [Z, Matrix.one_apply] <;> linarith

structure Test (e s c : ℝ) (H W R S : Mat m) : Prop where
  dual : Dual e H
  sym : Wᵀ = W
  fixed : H * W = W * H
  large : NN (W * W - c • 1)
  front : NN (br (T m) W)
  err : NN R
  revErr : H * S = R * H
  identity : br (D e m) W = (2*s) • (W*W) + R + S

variable {H W R S : Mat m}

theorem Test.double (h : Test e s c H W R S) :
    ∃ G U V : Mat (m+1+m), Test e s (2*c) G (twice W) U V := by
  obtain ⟨G,g,swap⟩ := h.dual.join h.dual rfl
  have act {A A' B B' : Mat m} {Y Y' : Bit} (a : H*A = A'*H)
      (y : had*Y = Y'*had) (b : H*B = B'*H) :
      G * box A Y B = box B' Y' A' * G := swap _ _ _ _ _ _ a y b
  have one : H*1 = 1*H := by simp
  have idb : had*1 = 1*had := by simp
  have turn : H * br (L m) W = br (T m) W * H := by
    rw [br, br, mul_add, add_mul, ← mul_assoc, ← mul_assoc H W, h.dual.right, h.fixed,
      mul_assoc, h.fixed, mul_assoc W, h.dual.right, mul_assoc, mul_assoc]
  refine ⟨G, copies R + cost (br (T m) W), copies S + cost' (br (L m) W),
    g, ?_, ?_, ?_, ?_, h.err.copies.add h.front.cost, ?_, ?_⟩
  · rw [twice, transpose_add, box_tr, box_tr, transpose_one, X_tr, Z_tr, h.sym]
  · rw [twice, mul_add, add_mul, act h.fixed had_X one, act one had_Z h.fixed]
    exact add_comm _ _
  · rw [twice_sq]
    have eq : copies (W*W - c • 1) = copies (W*W) - (2*c) • 1 := by
      rw [sub_eq_add_neg, ← neg_smul, copies_add, copies_smul,
        show copies (1 : Mat m) = 1 + 1 by rw [copies, box_one]]
      module
    rw [← eq]
    exact h.large.copies
  · rw [twice_left]
    exact h.front.tensor (nn_one m)
  · unfold copies cost cost'
    rw [mul_add, add_mul, mul_sub, sub_mul, mul_add, add_mul, act turn idb one,
      act turn had_X h.dual.left, act h.revErr idb one, act one idb h.revErr]
    congr 1; exact add_comm _ _
  · rw [twice_charge, h.identity, copies_add, copies_add, copies_smul, twice_sq]
    abel

theorem initial (he : 0 < e) {u : Cube m → ℝ} (hu : Good (D e m) u s) :
    ∃ c : ℝ, 0 < c ∧ ∃ H W R S : Mat m, Test e s c H W R S := by
  obtain ⟨H,h⟩ := exists_dual e m
  let W := vecMulVec u u
  have hw : NN W := fun x y => mul_nonneg (hu.nonneg x) (hu.nonneg y)
  have sq : W * W = W := by
    rw [show W = vecMulVec u u from rfl, vecMulVec_mul_vecMulVec, hu.unit, one_smul]
  have st := site he m
  have ht : NN (T m) := st.tpos
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => u i * u i)
    Finset.univ_nonempty
  have hp := hu.pos st.neg st.conn i
  refine ⟨u i * u i, mul_pos hp hp, H, W, 0, 0, h, transpose_vecMulVec _ _,
    h.projector he hu, ?_, (ht.mul hw).add (hw.mul ht), fun _ _ => le_rfl, by simp, ?_⟩
  · rw [sq]
    intro x y
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split
    · subst y; rw [mul_one]; exact sub_nonneg.mpr (hi x (Finset.mem_univ _))
    · rw [mul_zero, sub_zero]; exact hw x y
  · rw [br, sq, add_zero, add_zero]
    unfold W
    rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, st.dsym, hu.eig]
    ext; simp [vecMulVec]; ring

theorem Test.lower (h : Test e s c H W R S) (he : 0 < e) (hs : 0 < s)
    (v : Cube m → ℝ) : s^2 * c * (v ⬝ᵥ v) ≤ q (D e m) v := by
  obtain ⟨u,t,hu⟩ := exists_good (site he m).dsym (site he m).neg (site he m).conn
  have er := h.err.expect hu.nonneg
  have es := h.dual.expect he hu h.err h.revErr
  have lo := h.large.expect hu.nonneg
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, hu.unit,
    smul_eq_mul, mul_one, ← q_eq h.sym] at lo
  have key := congrArg (fun M => u ⬝ᵥ (M *ᵥ u)) h.identity
  rw [br, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
    symm_dot (site he m).dsym, symm_dot h.sym u (D e m *ᵥ u), dotProduct_comm (W *ᵥ u) (D e m *ᵥ u),
    add_mulVec, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_smul, smul_eq_mul, ← q_eq h.sym] at key
  have gap := dot_self_nonneg (D e m *ᵥ u - s • (W *ᵥ u))
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, dotProduct_comm (W *ᵥ u) (D e m *ᵥ u)] at gap
  have en : q (D e m) u = t^2 := by
    rw [q_eq (site he m).dsym, hu.sq, dotProduct_smul, hu.unit, smul_eq_mul, mul_one]
  apply le_trans _ (hu.least v)
  refine mul_le_mul_of_nonneg_right ?_ (dot_self_nonneg v)
  rw [← en]
  unfold q at lo key ⊢
  have key' := congrArg (fun x => s*x) key
  linarith only [gap, mul_nonneg hs.le er, mul_nonneg hs.le es,
    mul_nonneg (sq_nonneg s) lo, key']

end
end Theory.KitaevCut.Join
