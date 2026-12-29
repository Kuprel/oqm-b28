import FieldSoft

/-! A two-site matrix at the left end of a window. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Window.Dual
open Finset _root_.Theory.KitaevCut.Window.Field
noncomputable section

variable {n c : ℕ}

/-- The entry depends on a two-bit word. The sum uses the XOR difference. -/
def localK (c : ℕ) (K : Mat) : Op where
  toFun φ x := ∑ t ∈ range (2^2), K (x/2^c%2^2) ((x/2^c%2^2) ^^^ t) * φ (x ^^^ (t <<< c))
  map_add' _ _ := by funext x; simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' _ _ := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem localK_apply (c : ℕ) (K : Mat) (φ : ℕ → ℝ) (x : ℕ) :
    localK c K φ x = ∑ t ∈ range (2^2), K (x/2^c%2^2) ((x/2^c%2^2) ^^^ t) * φ (x ^^^ (t <<< c)) := rfl

theorem localK_Lo (c : ℕ) (K : Mat) {i : ℕ} (hi : i < c) : Commute (localK c K) (Lo i) := by
  ext φ x
  show localK c K (Lo i φ) x = Lo i (localK c K φ) x
  rw [Lo_apply, localK_apply, localK_apply, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Lo_apply, sgnb, sgnb, Nat.testBit_xor, Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and, Bool.xor_false]
  ring

theorem localK_Jo (c : ℕ) (K : Mat) {i : ℕ} (hi : i+1 < c) : Commute (localK c K) (Jo i) := by
  ext φ x
  show localK c K (Jo i φ) x = Jo i (localK c K φ) x
  have e : (x ^^^ (3 <<< i))/2^c = x/2^c := by
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt (three_lt hi), Nat.xor_zero]
  rw [Jo_apply, localK_apply, localK_apply, e]
  refine sum_congr rfl fun t _ => ?_
  rw [Jo_apply, Nat.xor_assoc, Nat.xor_comm (t <<< c), ← Nat.xor_assoc]

def Twist (K : Mat) := ∀ i < 2^2, ∀ j < 2^2, K (i ^^^ 1) (j ^^^ 1) = K j i

theorem localK_swap (c : ℕ) {K : Mat} (s : Twist K) :
    Jo c * localK (c+1) K = localK (c+1) (fun i j => K j i) * Jo c := by
  ext φ x
  show Jo c (localK (c+1) K φ) x = localK (c+1) (fun i j => K j i) (Jo c φ) x
  have e : (x ^^^ (3 <<< c))/2^(c+1)%2^2 = (x/2^(c+1)%2^2) ^^^ 1 := by
    have d : (3 <<< c)/2^(c+1) = 1 := by
      rw [Nat.shiftLeft_eq, pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]
    rw [Nat.xor_div_two_pow, d, Nat.xor_mod_two_pow, Nat.mod_eq_of_lt (show 1 < 2^2 by decide)]
  rw [Jo_apply, localK_apply, localK_apply, e]
  refine sum_congr rfl fun t ht => ?_
  have u : x / 2^(c+1)%2^2 < 2^2 := Nat.mod_lt _ (by positivity)
  have a := s _ u _ (Nat.xor_lt_two_pow u (mem_range.1 ht))
  rw [Nat.xor_assoc _ t 1, Nat.xor_comm t 1, ← Nat.xor_assoc] at a
  rw [a, Jo_apply, Nat.xor_assoc x, Nat.xor_comm (3 <<< c), ← Nat.xor_assoc]

theorem localK_adj (hc : c+2 ≤ n) (K : Mat) :
    Adj n (localK c K) (localK c (fun i j => K j i)) := fun φ ψ => by
  simp only [localK_apply, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := range (2^n))]
  refine sum_congr rfl fun t ht => ?_
  have ht := mem_range.1 ht
  have l : t <<< c < 2^n := by
    rw [Nat.shiftLeft_eq]
    calc _ < 2^2*2^c := Nat.mul_lt_mul_of_pos_right ht (by positivity)
      _ = 2^(c+2) := by rw [pow_add, mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hc
  have e : (t <<< c)/2^c = t := by rw [Nat.shiftLeft_eq, Nat.mul_div_cancel _ (by positivity)]
  rw [← flip_sum l]
  refine sum_congr rfl fun x _ => ?_
  rw [Nat.xor_div_two_pow, e, Nat.xor_mod_two_pow, Nat.mod_eq_of_lt ht, Nat.xor_assoc, Nat.xor_self,
    Nat.xor_zero, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  ring

end
end Theory.KitaevCut.Window.Dual
