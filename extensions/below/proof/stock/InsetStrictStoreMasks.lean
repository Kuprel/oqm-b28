import InsetStrictStoreLanes

/-!
# Decoding the three bit masks
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open Guard

def coeff (X : Rows) (i j : ℕ) : ℤ := (lane (X i) j : ℤ) - 2^173

structure Mask (n m i : ℕ) : Prop where
  size : m < place n
  test : ∀ j < n, lane m j ≤ 1
  hit : lane m i = 1

theorem lane_and (x y i : ℕ) :
    lane (x &&& y) i = lane x i &&& lane y i := by
  unfold lane base
  rw [Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem lane_all (x i : ℕ) : lane x i &&& (base-1) = lane x i :=
  (Nat.and_two_pow_sub_one_eq_mod _ 544).trans (Nat.mod_eq_of_lt (lane_lt _ _))

theorem split {x i k t : ℕ} (hd : base-1 = (base-2^k) ||| (2^k-1))
    (h : lane x i &&& (base-2^k) = t) :
    t ≤ lane x i ∧ lane x i < t + 2^k := by
  have H := lane_all x i
  rw [hd,Nat.and_or_distrib_left,h,Nat.and_two_pow_sub_one_eq_mod] at H
  constructor
  · exact Nat.left_le_or.trans_eq H
  · exact H.symm.trans_lt (Nat.or_le_add.trans_lt
      (Nat.add_lt_add_left (Nat.mod_lt _ (by positivity)) _))

variable {n m i j : ℕ} {X : Rows}

theorem size_ok (h : sizeTest n (X i) = true) (hj : j < 4*n+2) :
    |coeff X i j| ≤ 2^173 := by
  simp only [sizeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  have ht := congrArg (fun x => lane x j) h.2
  rw [lane_and,lane_constant (by decide) hj,show lane 0 j = 0 by simp [lane]] at ht
  have hh := (split (k := 174) (by decide) ht).2
  unfold coeff
  rw [abs_le]
  omega

theorem parity_ok (h : parityTest m (X i) = true) (hj : j < 4*n+2)
    (hm : Mask (4*n+2) m j) : coeff X i j = 0 := by
  simp only [parityTest,decide_eq_true_eq] at h
  have ht := congrArg (fun x => lane x j) h
  rw [lane_and,lane_mask hm.size hm.test hj hm.hit (by decide),
    lane_mask hm.size hm.test hj hm.hit (by decide),lane_all] at ht
  simp [coeff,ht]

theorem near_ok {f : ℕ → ℤ} (h : nearTest n m (weigh (4*n+2) f) = true)
    (hb : ∀ k < 4*n+2, |f k| ≤ 2^541) (hj : j < 4*n+2)
    (hm : Mask (4*n+2) m j) : |f j| ≤ 2^370 := by
  simp only [nearTest,decide_eq_true_eq] at h
  have ht := congrArg (fun x => lane x j) h
  rw [lane_and,lane_mask hm.size hm.test hj hm.hit (by decide),
    lane_mask hm.size hm.test hj hm.hit (by decide)] at ht
  have he := split (k := 371) (by decide) ht
  have hr := take_signed (f := f) (b := 2^542+2^370) (by
    intro k hk
    have h₁ := abs_le.mp (hb k hk)
    norm_num [base]
    omega) hj
  rw [abs_le]
  omega

end Theory.KitaevCut.Inset.Machine.StrictStorage
