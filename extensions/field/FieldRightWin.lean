import FieldEnd

/-! Window formulas for a skew boundary matrix, including the adjacent site. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Window.Field
open Finset
noncomputable section

def sq (h : ℕ) (K : Mat) : Mat := fun x y =>
  ∑ z ∈ range (2^(h+1)), rgt h K z x * rgt h K z y
def lin (h : ℕ) (K : Mat) : Mat := fun x y => rgt h K (x ^^^ (1 <<< h)) y

theorem act_one {lo h u z v : ℕ} (hu : u < 2^lo) (hz : z < 2^(h+1)) (Λ : Mat) (φ : ℕ → ℝ) :
    act (lo+h) (wide lo Λ) φ (u+2^lo*(z+2^(h+1)*v)) = ∑ y ∈ range (2^(h+1)), rgt h Λ z y * φ (u+2^lo*(y+2^(h+1)*v)) := by
  have m := Nat.mod_lt z (show 0 < 2^h by positivity)
  have e : z = z%2^h + 2^h*(z/2^h) := (Nat.mod_add_div _ _).symm
  have h1 : z/2^h < 2^1 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]; exact hz
  have b : u+2^lo*(z%2^h) < 2^(lo+h) := by
    rw [pow_add]
    calc _ < 2^lo + 2^lo*(z%2^h) := by omega
      _ = 2^lo*(z%2^h+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ m
  have s : u+2^lo*(z+2^(h+1)*v) = (u+2^lo*(z%2^h)) + 2^(lo+h)*(z/2^h+2*v) := by
    conv_lhs => rw [e]
    rw [pow_add, pow_add]; ring
  rw [s, act_apply _ _ b, split_pow]
  rw [sum_eq_single u]
  · symm
    rw [split_pow, sum_comm, sum_eq_single (z/2^h)]
    · refine sum_congr rfl fun y hy => ?_
      have hy := mem_range.1 hy
      rw [rgt, (low_div hy).1, (low_div hy).2, ite_eq_left rfl, wide, (low_div hu).1, (low_div hu).1, (low_div hu).2, (low_div hu).2, ite_eq_left rfl]
      congr 2; rw [pow_add, pow_add]; ring
    · intro c _ hc
      refine sum_eq_zero fun y hy => ?_
      rw [rgt, (low_div (mem_range.1 hy)).2, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hc)), zero_mul]
    · intro hn; exact absurd (mem_range.2 h1) hn
  · intro u' hu' hne
    refine sum_eq_zero fun y _ => ?_
    rw [wide, (low_div hu).1, (low_div (mem_range.1 hu')).1, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hne)), zero_mul]
  · intro hn; exact absurd (mem_range.2 hu) hn

theorem Q_sq {n lo h : ℕ} (hn : lo+h+1 ≤ n) (Λ : Mat) (φ : ℕ → ℝ) :
    Q n lo (h+1) (sq h Λ) φ = ∑ x ∈ range (2^n), act (lo+h) (wide lo Λ) φ x^2 := by
  rw [split3 (show lo+(h+1) ≤ n by omega), Q]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => ?_
  symm
  rw [sum_congr rfl fun z hz => by rw [act_one (mem_range.1 hu) (mem_range.1 hz)]]
  symm
  simp only [sq, sum_mul]
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [pow_two, sum_mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem Q_lin {n lo h : ℕ} (hn : lo+h+1 ≤ n) (Λ : Mat) (φ : ℕ → ℝ) :
    Q n lo (h+1) (lin h Λ) φ = ∑ x ∈ range (2^n), φ x * act (lo+h) (wide lo Λ) φ (x ^^^ (1 <<< (lo+h))) := by
  rw [split3 (show lo+(h+1) ≤ n by omega), Q]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => sum_congr rfl fun x hx => ?_
  have hu := mem_range.1 hu
  have hx := mem_range.1 hx
  have t : 1 <<< h < 2^(h+1) := by rw [Nat.shiftLeft_eq,one_mul,pow_succ]; have : (0:ℕ) < 2^h := (by positivity); omega
  have e : (1 <<< (lo+h)) = (1 <<< h) <<< lo := by
    rw [← Nat.shiftLeft_add, add_comm]
  rw [e, xor_mid hu hx t, act_one hu (Nat.xor_lt_two_pow hx t), mul_sum]
  exact sum_congr rfl fun y _ => by rw [lin]; ring

def linR (K : Mat) : Mat := lin 5 (jump (fun u => sgnb u 4) K)
def sqR (K : Mat) : Mat := sq 5 K

theorem skew_wide (lo : ℕ) {K : Mat} (s : Skew (2^5) K) : Skew (2^(lo+5)) (wide lo K) := by
  intro u hu w hw
  have f : ∀ z < 2^(lo+5), z/2^lo < 2^5 := fun z hz => by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]; exact hz
  rw [wide, wide]
  by_cases c : u%2^lo = w%2^lo
  · rw [ite_eq_left c, ite_eq_left c.symm, s _ (f u hu) _ (f w hw)]
  · simp [c, Ne.symm c]

theorem jump_wide (lo : ℕ) (K : Mat) :
    wide lo (jump (fun u => sgnb u 4) K) = jump (fun u => sgnb u (lo+4)) (wide lo K) := by
  have e : ∀ x, sgnb (x / 2^lo) 4 = sgnb x (lo+4) := by
    intro x
    rw [sgnb,sgnb,← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  funext x y
  simp only [jump, wide, e]
  split <;> ring

theorem right_win {e : ℝ} (he : 0 < e) {n lo : ℕ} (hn : lo+6 ≤ n) {K : Mat}
    (s : Skew (2^5) K) (φ : ℕ → ℝ) :
    Q n lo 6 (linR K) φ - Q n lo 6 (sqR K) φ + ∑ k ∈ range (lo+5), hh (1+e) n k φ ≤
      En (1+e) n φ := by
  have r := skew_right he (show lo+4+1 < n by omega) (skew_wide lo s) φ
  rw [sqR,linR,Q_sq hn, Q_lin hn,jump_wide, En, show n+1 = (lo+5)+(n-(lo+4)) by omega,
    sum_range_add _ (lo+5) (n-(lo+4))]
  have : ∑ k ∈ range (n-(lo+4)), hh (1+e) n (lo+4+(k+1)) φ =
      ∑ k ∈ range (n-(lo+4)), hh (1+e) n (lo+5+k) φ :=
    sum_congr rfl fun k _ => by rw [show lo+4+(k+1) = lo+5+k by ring]
  rw [this] at r
  linarith

end
end Theory.KitaevCut.Window.Field
