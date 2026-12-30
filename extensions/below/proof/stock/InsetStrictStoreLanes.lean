import InsetStrictStoreEvaluate

/-!
# Signed expansions in radix 2^544
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open Finset

def weigh (n : ℕ) (f : ℕ → ℤ) : ℤ := ∑ i ∈ range n, (base:ℤ)^i * f i

theorem place_eq (n : ℕ) : place n = base^n := by
  rw [place,Nat.shiftLeft_eq,one_mul,base,pow_mul]

theorem lane_eq (x i : ℕ) : lane x i = x / base^i % base := by
  rw [lane,Nat.shiftRight_eq_div_pow,base,pow_mul]

theorem lane_lt (x i : ℕ) : lane x i < base := Nat.mod_lt _ (by decide)

theorem ones_eq (n : ℕ) : ones n = ∑ i ∈ range n, base^i := by
  rw [ones,place_eq,Nat.geomSum_eq (show 2 ≤ base by decide)]

theorem expand {n x : ℕ} (h : x < place n) :
    x = ∑ i ∈ range n, base^i * lane x i := by
  simp only [lane_eq]
  rw [← Guard.unpack,← place_eq]
  exact (Nat.mod_eq_of_lt h).symm

theorem signed {n x : ℕ} (b : ℕ) (h : x < place n) :
    lift n b x = weigh n (fun i => (lane x i:ℤ) - b) := by
  have hh := congrArg (fun t : ℕ => (t:ℤ)) (expand h)
  unfold lift weigh
  rw [ones_eq]
  push_cast at hh ⊢
  rw [hh,Finset.mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem take_digit {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < base) :
    ∀ i < n, lane (∑ j ∈ range n, base^j * f j) i = f i := by
  simp only [lane_eq]
  induction n generalizing f with
  | zero => intro _ h; omega
  | succ n ih =>
    have hd : (∑ i ∈ range (n+1), base^i * f i) / base =
          (∑ i ∈ range n, base^i * f (i+1)) ∧
        (∑ i ∈ range (n+1), base^i * f i) % base = f 0 := by
      apply (Nat.div_mod_unique (show 0 < base by decide)).mpr
      refine ⟨?_,hf 0 (by omega)⟩
      rw [sum_range_succ',Finset.mul_sum]
      simp only [pow_zero,one_mul,pow_succ',mul_assoc]
      exact Nat.add_comm _ _
    intro k h
    cases k with
    | zero => simpa only [pow_zero,Nat.div_one] using hd.2
    | succ k =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,hd.1]
      exact ih (f := fun j => f (j+1)) (fun i hi => hf _ (by omega)) k (by omega)

theorem take_signed {n b i : ℕ} {f : ℕ → ℤ}
    (h : ∀ j < n, 0 ≤ f j + b ∧ f j + b < base) (hi : i < n) :
    (lane (biased n b (weigh n f)) i:ℤ) = f i + b := by
  let g : ℕ → ℕ := fun j => (f j + b).toNat
  have hg (j : ℕ) (hj : j < n) : (g j:ℤ) = f j + b := Int.toNat_of_nonneg (h j hj).1
  have ht (j : ℕ) (hj : j < n) : g j < base := by
    zify
    rw [hg j hj]
    exact (h j hj).2
  have he : biased n b (weigh n f) = ∑ j ∈ range n, base^j * g j := by
    unfold biased weigh
    rw [← Int.toNat_natCast (∑ j ∈ range n, base^j * g j)]
    congr 1
    rw [ones_eq]
    push_cast
    rw [Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [hg j (mem_range.mp hj)]
    ring
  rw [he,take_digit ht i hi,hg i hi]

theorem lane_constant {n k i : ℕ} (hk : k < base) (hi : i < n) :
    lane (k * ones n) i = k := by
  rw [ones_eq,Finset.mul_sum]
  simpa only [mul_comm k] using
    (take_digit (f := fun _ => k) (fun _ _ => hk) i hi)

theorem lane_mask {n k m i : ℕ} (hm : m < place n)
    (h : ∀ j < n, lane m j ≤ 1) (hi : i < n) (hit : lane m i = 1) (hk : k < base) :
    lane (k * m) i = k := by
  have hs (j : ℕ) (hj : j < n) : k * lane m j < base :=
    (Nat.mul_le_mul_left k (h j hj)).trans_lt (by simpa using hk)
  have he : k * m = ∑ j ∈ range n, base^j * (k * lane m j) := by
    calc
      _ = k * (∑ j ∈ range n, base^j * lane m j) := congrArg _ (expand hm)
      _ = _ := by rw [Finset.mul_sum];simp only [mul_left_comm k]
  rw [he,take_digit hs i hi,hit,mul_one]

end Theory.KitaevCut.Inset.Machine.StrictStorage
