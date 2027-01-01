import CutDotExact

/-!
# Combine packed blocks to obtain each local signed overlap
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

namespace Theory.KitaevCut.CutDot
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits
noncomputable section

variable {n j k i s r m l c : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

noncomputable def blockDot (k : ℕ) : ∀ c, (Cube c → ℕ) → (Cube c → ℕ) → ℤ
  | 0, W, Y => contract k 0 k (W ()) (Y ())
  | c+1, W, Y => blockDot k c (W ∘ Sum.inl) (Y ∘ Sum.inl) +
                  blockDot k c (W ∘ Sum.inr) (Y ∘ Sum.inr)

noncomputable def total (k : ℕ) : ∀ c, (Cube c → ℕ) → ℕ → ℤ
  | 0, W, i => contract k i i (W ()) (W ())
  | c+1, W, 0 => 2 * blockDot k c (W ∘ Sum.inl) (W ∘ Sum.inr)
  | c+1, W, i+1 => total k c (W ∘ Sum.inl) i - total k c (W ∘ Sum.inr) i

theorem separate (f : Cube (n+1) → ℤ) :
    ∑ x, f x = (∑ x : Cube n, f (Sum.inl x)) + ∑ x : Cube n, f (Sum.inr x) :=
  Fintype.sum_sum_type f

def fit (k c : ℕ) (W : Cube c → ℕ) : Prop := ∀ i, small width 112 (2^k) (W i) = true

variable {W Y : Cube c → ℕ}

theorem dot_ok (hn : k ≤ 30) (hw : fit k c W) (hy : fit k c Y) :
    blockDot k c W Y = ∑ x, join k c W x * join k c Y x := by
  induction c with
  | zero =>
    rw [blockDot,pair hn (Nat.zero_le _) (le_refl k) (hw ()) (hy ())]
    apply sum_congr rfl
    intro x _
    change raw width k (W ()) x * (1 * raw width k (Y ()) (flip k k x)) = _
    rw [flip_last,one_mul]
    rfl
  | succ c ih =>
    erw [blockDot,separate (n := k+c)]
    rw [ih (W := W ∘ Sum.inl) (Y := Y ∘ Sum.inl) (fun i => hw _) (fun i => hy _),
        ih (W := W ∘ Sum.inr) (Y := Y ∘ Sum.inr) (fun i => hw _) (fun i => hy _)]
    rfl

theorem total_ok (hn : k ≤ 30) (hw : fit k c W) (hi : i ≤ k+c) :
    total k c W i = ∑ x, join k c W x * term (join k c W) i i x := by
  induction c generalizing i with
  | zero => exact pair hn hi hi (hw ()) (hw ())
  | succ c ih =>
    cases i with
    | zero =>
      erw [total,dot_ok hn (W := W ∘ Sum.inl) (Y := W ∘ Sum.inr)
          (fun i => hw _) (fun i => hw _),two_mul,separate (n := k+c)]
      congr 1
      · refine sum_congr rfl fun x _ => ?_
        change join k c (W ∘ Sum.inl) x * join k c (W ∘ Sum.inr) x =
          join k c (W ∘ Sum.inl) x * (1 * join k c (W ∘ Sum.inr) x)
        rw [one_mul]
      · refine sum_congr rfl fun x _ => ?_
        change join k c (W ∘ Sum.inl) x * join k c (W ∘ Sum.inr) x =
          join k c (W ∘ Sum.inr) x * (1 * join k c (W ∘ Sum.inl) x)
        rw [one_mul,mul_comm]
    | succ i =>
      have h : i ≤ k+c := by omega
      erw [total, ih (W := W ∘ Sum.inl) (fun i => hw _) h,
        ih (W := W ∘ Sum.inr) (fun i => hw _) h, separate (n := k+c),sub_eq_add_neg,← sum_neg_distrib]
      congr 1
      · refine sum_congr rfl fun x _ => ?_
        erw [termL]
        rfl
      · refine sum_congr rfl fun x _ => ?_
        erw [termR,mul_neg]
        rfl

end
end Theory.KitaevCut.CutDot
