import SourcePolyTest

/-!
# Variable-width slots for signed coefficients
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.PackedCut
open Finset Matrix KitaevLimit Set SourcePoly Theory.KitaevCut.Localization
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ : ℝ} {l : ℕ}

def dig (s x i : ℕ) : ℕ := (x >>> (s*i)) &&& (2^s-1)

def pk (s : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, f i * 2^(s*i)

theorem pk_lt {f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i < 2^s) : pk s f n < 2^(s*n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have a := ih fun i hi => h i (by omega)
    have b := h n n.lt_succ_self
    rw [pk, sum_range_succ, ← pk, show s*(n+1) = s + s*n by ring, pow_add]
    have : (f n + 1) * 2^(s*n) ≤ 2^s * 2^(s*n) := Nat.mul_le_mul_right _ b
    linarith [this, add_mul (f n) 1 (2^(s*n))]

theorem dig_eq (x i : ℕ) : dig s x i = x / 2^(s*i) % 2^s := by
  have : dig s x i = (x >>> (s*i)) &&& (2^s-1) := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem dig_pk {f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i < 2^s) {i : ℕ} (hi : i < n) : dig s (pk s f n) i = f i := by
  rw [dig_eq]
  induction n with
  | zero => omega
  | succ n ih =>
    have a := pk_lt fun i (hi : i < n) => h i (by omega)
    rw [pk, sum_range_succ, ← pk]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
    · have e : f n * 2^(s*n) = 2^(s*i) * (2^s * (f n * 2^(s*(n-i-1)))) := by
        have : s*n = s*i + (s + s*(n-i-1)) := by
          conv => rhs; arg 2; arg 1; rw [← mul_one s]
          rw [← mul_add,← mul_add,show i+(1+(n-i-1))=n by omega]
        rw [this, pow_add, pow_add]; ring
      rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact ih (fun i hi => h i (by omega)) h1
    · subst h1
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt a, zero_add, Nat.mod_eq_of_lt (h i hi)]

theorem unpack (x n : ℕ) (h : x < 2^(s*n)) : pk s (dig s x) n = x := by
  induction n generalizing x with
  | zero => simp [pk] at h ⊢; omega
  | succ n ih =>
    have hm : x % 2^(s*n) < 2^(s*n) := Nat.mod_lt _ (by positivity)
    have e : pk s (dig s x) n = pk s (dig s (x % 2^(s*n))) n := by
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      congr 1
      rw [dig_eq, dig_eq, show s*n = s*i + s*(n-i) by rw [← mul_add, Nat.add_sub_of_le hi.le], pow_add, Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by simpa using Nat.mul_le_mul_left s (show 1 ≤ n-i by omega)))]
    rw [pk, sum_range_succ, ← pk, e, ih _ hm, dig_eq, Nat.mod_eq_of_lt (a := x / 2^(s*n))]
    · exact Nat.mod_add_div' _ _
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact h.trans_le (Nat.pow_le_pow_right (by norm_num) (by rw [mul_add,mul_one,add_comm]))

def broadcast (s m z : ℕ) : ℕ := (((1 : ℕ) <<< (s*m)) - 1) / (2^s-1) * z

theorem broadcast_eq (hs : 0 < s) (m z : ℕ) : broadcast s m z = pk s (fun _ => z) m := by
  have e : (2:ℕ)^(s*m) = pk s (fun _ => 1) m * (2^s-1) + 1 := by
    induction m with
    | zero => simp [pk]
    | succ m ih =>
      rw [pk,sum_range_succ,← pk,show s*(m+1) = s*m + s by ring,pow_add]
      generalize pk s (fun _ => 1) m = u at ih ⊢
      have hh : 2^s = 2^s-1+1 := (Nat.sub_add_cancel (show 1 ≤ (2:ℕ)^s from Nat.pow_pos (by decide))).symm
      rw [ih]
      nlinarith [congrArg (fun z => (u * (2^s-1) + 1)*z) hh]
  rw [broadcast,Nat.shiftLeft_eq,one_mul,e,Nat.add_sub_cancel,Nat.mul_div_cancel _ (Nat.sub_pos_of_lt (Nat.one_lt_two_pow hs.ne'))]
  simp [pk,Finset.mul_sum,mul_comm]

theorem dig_and (x y i : ℕ) : dig s (x &&& y) i = dig s x i &&& dig s y i := by
  rw [dig_eq,dig_eq,dig_eq,Nat.and_div_two_pow,Nat.and_mod_two_pow]

def small (s r m x : ℕ) : Bool := x &&& broadcast s m (2*2^r-1) == x

theorem small_true {x : ℕ} (hb : 2*2^r < 2^s) (h : small s r m x = true) :
    x < 2^(s*m) ∧ ∀ i < m, dig s x i < 2*2^r := by
  have hs : 0 < s := by
    by_contra! e
    simp [Nat.eq_zero_of_le_zero e] at hb
  have e : x &&& broadcast s m (2*2^r-1) = x := Nat.eq_of_beq_eq_true h
  rw [broadcast_eq hs] at e
  have p : ∀ _i < m, 2*2^r-1 < 2^s := fun _ _ => by omega
  constructor
  · rw [← e]
    exact Nat.and_le_right.trans_lt (pk_lt (f := fun _ => 2*2^r-1) p)
  · intro i hi
    have d := congrArg (fun t => dig s t i) e
    rw [dig_and,dig_pk (f := fun _ => 2*2^r-1) p hi] at d
    have := Nat.and_le_right (n := dig s x i) (m := 2*2^r-1)
    have : 0 < 2^r := by positivity
    omega

def digit (s r x i : ℕ) : ℤ := (dig s x i : ℤ) - ↑(2^r : ℕ)

def signed (s r m x : ℕ) : ℤ := (x : ℤ) - ↑(broadcast s m (2^r))

theorem digit_le {x : ℕ} (hb : 2*2^r < 2^s) (h : small s r m x = true) (hi : i < m) :
    |digit s r x i| ≤ (2:ℤ)^r := by
  have := (small_true hb h).2 i hi
  have e : (dig s x i : ℤ) < 2*2^r := by exact_mod_cast this
  rw [digit,abs_le]
  push_cast
  omega

theorem signed_sum {x : ℕ} (hs : 0 < s) (hb : 2*2^r < 2^s) (h : small s r m x = true) :
    (signed s r m x : ℝ) =
       ∑ i ∈ Finset.range m, ((2:ℝ)^s)^i * ↑(digit s r x i) := by
  have a := unpack x m (small_true hb h).1
  rw [signed,broadcast_eq hs]
  push_cast
  nth_rw 1 [← a]
  rw [pk,pk]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [digit,pow_mul]
  push_cast
  ring

end
end Theory.KitaevCut.PackedCut
