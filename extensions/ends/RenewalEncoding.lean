import RenewalRestore

/-!
# Finite coefficients for a fixed middle word

A column is a list of series indexed by a finite set. On either side,
a linear map evaluates that list or appends one letter next to the
middle. The matrix of splits is bilinear in the two columns.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix
noncomputable section

def letter : Word → Series
  | [] => empty
  | i :: w => put i (letter w)

theorem letter_append (v w : Word) : letter (v ++ w) = letter v ⋆ᵣ letter w := by
  induction v with
  | nil => simp [letter]
  | cons i v ih => simp [letter,ih]

theorem letter_cons (i : Bool) (w : Word) :
    letter (i :: w) = letter [i] ⋆ᵣ letter w := letter_append [i] w

def joinLeft (p : Series) : Series →ₗ[ℝ] Series where
  toFun v := p ⋆ᵣ v
  map_add' u v := Renewal.mul_add p u v
  map_smul' c v := Renewal.mul_smul p v c

def joinRight (p : Series) : Series →ₗ[ℝ] Series where
  toFun v := v ⋆ᵣ p
  map_add' u v := Renewal.add_mul u v p
  map_smul' c v := Renewal.smul_mul v p c

def along (n : ℕ) (h : Series) : Series →ₗ[ℝ] ℝ where
  toFun f := nodes n (h*f)
  map_add' u v := by rw [_root_.mul_add,nodes_add]
  map_smul' c v := by rw [_root_.mul_smul_comm,nodes_smul]; rfl

variable {I J L R : Type}

def split (φ : Series →ₗ[ℝ] ℝ) (p : I → Series) (q : J → Series) (w : Word) :
    Matrix I J ℝ := Matrix.of fun i j => φ (p i ⋆ᵣ letter w ⋆ᵣ q j)

def rows [Fintype L] (A : Matrix I L ℝ) (p : L → Series) (i : I) :=
  ∑ k, A i k • p k

theorem split_map_left [Fintype L] (φ : Series →ₗ[ℝ] ℝ) (p : L → Series) (q : J → Series)
    (w : Word) (A : Matrix I L ℝ) :
    A * split φ p q w = split φ (rows A p) q w := by
  ext i j
  simp only [Matrix.mul_apply,split,of_apply,rows]
  change _ = φ (joinRight (letter w ⋆ᵣ q j) _)
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

theorem split_map_right [Fintype R] (φ : Series →ₗ[ℝ] ℝ) (p : I → Series) (q : R → Series)
    (w : Word) (B : Matrix J R ℝ) :
    split φ p q w * Bᵀ = split φ p (rows B q) w := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,split,of_apply,rows]
  change _ = φ (joinLeft (p i) (joinLeft (letter w) _))
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl (fun k _ => _root_.mul_comm _ _)

structure Encodes [Fintype L] (a : Ports I L) (p : I → Series) (v : L → Series)
    (left : Bool) : Prop where
  center : rows a.root v = p
  shift (i : Bool) (k : I) : rows (a.child i) v k =
    if left then p k ⋆ᵣ letter [i] else letter [i] ⋆ᵣ p k

theorem linked [Fintype L] [Fintype R] {a : Ports I L} {b : Ports J R}
    {p : I → Series} {q : J → Series} {v : L → Series} {u : R → Series}
    (ha : Encodes a p v true) (hb : Encodes b q u false) (φ : Series →ₗ[ℝ] ℝ)
    (w : Word) : Link a b (split φ p q) w (split φ v u w) := by
  constructor
  · rw [split_map_left,split_map_right,ha.center,hb.center]
  · intro i
    rw [split_map_left,split_map_right,hb.center]
    ext k l
    simp only [split,Matrix.of_apply,ha.shift,↓reduceIte,letter,put_mul,empty_mul,assoc]
  · intro j
    rw [split_map_left,split_map_right,ha.center]
    ext k l
    simp only [split,Matrix.of_apply,hb.shift,Bool.false_eq_true,↓reduceIte,
      letter_append,assoc]
  · intro i j
    rw [split_map_left,split_map_right]
    ext k l
    simp only [split,Matrix.of_apply,ha.shift,hb.shift,Bool.false_eq_true,↓reduceIte,
      List.cons_append,letter_append,letter,put_mul,empty_mul,assoc]

end
end Theory.KitaevCut.Renewal.Ends
