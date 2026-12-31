import ConeTestProduct

/-!
# Column checks with natural number witnesses
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.ConeTest
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def basis (j : Cube n) : Cube n → ℤ := fun i => if i = j then 1 else 0

theorem basis_entry (i j : Cube n) :
    (applyInt 1 0 n (basis j) i : ℝ) = direction n i j := by
  rw [cast_direction]
  simp [Matrix.mulVec,dotProduct,cast,basis]

abbrev Data (n : ℕ) := Cube n → Cube n → ℕ

def witness (Y : Data n) : Mat n := Matrix.of fun i j => (Y i j : ℝ) / 10000000000

def column (Y : Data n) (j : Cube n) : Cube n → ℤ := fun i => Y i j

def raw (a b : ℕ) (Y : Data n) (i j : Cube n) :=
  max (applyInt a 1000 n (column Y j) i) (applyInt b 1000 n (column Y j) i)

theorem eval_column (a : ℕ) (Y : Data n) (i j : Cube n) :
    (applyInt a 1000 n (column Y j) i : ℝ) =
      10000000000000 * (arm (a/1000) n * witness Y) i j := by
  rw [cast_arm (t:=(a:ℝ)/1000) (by push_cast;ring)]
  rw [Matrix.mul_apply,Matrix.mulVec,dotProduct]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [witness,cast,column]
  ring

theorem raw_cover (a b : ℕ) (Y : Data n) (i j : Cube n) :
    (raw a b Y i j : ℝ) = 10000000000000 * cover (a/1000) (b/1000) (witness Y) i j := by
  rw [raw,Int.cast_max,eval_column,eval_column,cover,mul_max_of_nonneg _ _ (by norm_num)]

def valid (a b : ℕ) (Y : Data n) (i j : Cube n) : Bool :=
  decide (raw a b Y i j + raw a b Y j i < 10000000000000 * applyInt 1 0 n (basis j) i)

theorem valid_cert (a b : ℕ) (Y : Data n)
    (h : ∀ i j : Cube n, valid a b Y i j = true) :
    Cert (a/1000) (b/1000) (witness Y) := by
  refine ⟨fun i j => div_nonneg (Nat.cast_nonneg (Y i j)) (show (0:ℝ) ≤ 10000000000 by norm_num),fun i j => ?_⟩
  have hh := of_decide_eq_true (h i j)
  have he := (Int.cast_lt (R:=ℝ)).mpr hh
  rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat,raw_cover,raw_cover,basis_entry,
    ← mul_add] at he
  exact lt_of_mul_lt_mul_left he (by norm_num)

end
end Theory.KitaevCut.ConeTest
