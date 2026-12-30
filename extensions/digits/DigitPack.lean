import DigitBounds

/-!
# Packing 128-bit fields

The digit extraction argument is the one used by Kitaev.Cut.PackSound
with a larger field size. It controls every coefficient simultaneously.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products.Rays
open _root_.Theory.KitaevCut.Products Matrix Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}

open Finset

def dig (x i : ℕ) : ℕ := (x >>> (128*i)) &&& (2^128-1)

def pk (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i * 2^(128*i)

theorem pk_lt {f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i < 2^128) : pk f n < 2^(128*n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have a := ih fun i hi => h i (by omega)
    have b := h n n.lt_succ_self
    rw [pk, sum_range_succ, ← pk, show 128*(n+1) = 128 + 128*n by ring, pow_add]
    have : (f n + 1) * 2^(128*n) ≤ 2^128 * 2^(128*n) := Nat.mul_le_mul_right _ b
    linarith [this, add_mul (f n) 1 (2^(128*n))]

theorem dig_eq (x i : ℕ) : dig x i = x / 2^(128*i) % 2^128 := by
  have : dig x i = (x >>> (128*i)) &&& (2^128-1) := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem dig_pk {f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i < 2^128) {i : ℕ} (hi : i < n) : dig (pk f n) i = f i := by
  rw [dig_eq]
  induction n with
  | zero => omega
  | succ n ih =>
    have a := pk_lt fun i (hi : i < n) => h i (by omega)
    rw [pk, sum_range_succ, ← pk]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
    · have e : f n * 2^(128*n) = 2^(128*i) * (2^128 * (f n * 2^(128*(n-i-1)))) := by
        have : 128*n = 128*i + (128 + 128*(n-i-1)) := by omega
        rw [this, pow_add, pow_add]; ring
      rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact ih (fun i hi => h i (by omega)) h1
    · subst h1
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt a, zero_add, Nat.mod_eq_of_lt (h i hi)]

theorem unpack (x n : ℕ) (h : x < 2^(128*n)) : pk (dig x) n = x := by
  induction n generalizing x with
  | zero => simp [pk] at h ⊢; omega
  | succ n ih =>
    have hm : x % 2^(128*n) < 2^(128*n) := Nat.mod_lt _ (by positivity)
    have e : pk (dig x) n = pk (dig (x % 2^(128*n))) n := by
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      congr 1
      rw [dig_eq, dig_eq, show 128*n = 128*i + 128*(n-i) by omega, pow_add, Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
    rw [pk, sum_range_succ, ← pk, e, ih _ hm, dig_eq, Nat.mod_eq_of_lt (a := x / 2^(128*n))]
    · exact Nat.mod_add_div' _ _
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

def broadcast (m z : ℕ) : ℕ := (((1 : ℕ) <<< (128*m)) - 1) / (2^128-1) * z

theorem broadcast_eq (m z : ℕ) : broadcast m z = pk (fun _ => z) m := by
  have e : (2:ℕ)^(128*m) = pk (fun _ => 1) m * (2^128-1) + 1 := by
    induction m with
    | zero => simp [pk]
    | succ m ih =>
      rw [pk,sum_range_succ,← pk,show 128*(m+1) = 128*m + 128 by ring,pow_add]
      generalize pk (fun _ => 1) m = s at ih ⊢
      rw [ih]
      norm_num
      ring
  rw [broadcast,Nat.shiftLeft_eq,one_mul,e,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by norm_num)]
  simp [pk,Finset.mul_sum,mul_comm]

theorem dig_and (x y i : ℕ) : dig (x &&& y) i = dig x i &&& dig y i := by
  rw [dig_eq,dig_eq,dig_eq,Nat.and_div_two_pow,Nat.and_mod_two_pow]

def checkSmall (m x : ℕ) : Bool := x &&& broadcast m (2^51-1) == x

theorem checkSmall_true {x : ℕ} (h : checkSmall m x = true) :
    x < 2^(128*m) ∧ ∀ i < m, dig x i < 2^51 := by
  have e : x &&& broadcast m (2^51-1) = x := Nat.eq_of_beq_eq_true h
  rw [broadcast_eq] at e
  have p : ∀ _i < m, (2:ℕ)^51-1 < 2^128 := fun _ _ => by norm_num
  constructor
  · rw [← e]
    exact Nat.and_le_right.trans_lt (pk_lt (f := fun _ => 2^51 - 1) p)
  · intro i hi
    have d := congrArg (fun t => dig t i) e
    rw [dig_and,dig_pk (f := fun _ => 2^51-1) p hi] at d
    have := Nat.and_le_right (n := dig x i) (m := 2^51-1)
    omega

end
end Theory.KitaevCut.Products.Rays
