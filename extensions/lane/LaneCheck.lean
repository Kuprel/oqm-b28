import LaneProduct

/-!
# Kernel checker for the two independent couplings
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def high (Y : Cube n → ℕ) (i j : Cube n) : ℕ :=
  max (digit n (product 98 1000 n Y i) j) (digit n (product 174 1000 n Y i) j)

theorem high_eq (hn : n ≤ 255) {Y : Cube n → ℕ} (hy : Compact Y) (i j : Cube n) :
    (high Y i j:ℤ) = (bias:ℤ) + raw 98 174 (decode Y) i j := by
  erw [high,Nat.cast_max,endpoint_entry (a:=98) (by decide) hn hy,
    endpoint_entry (a:=174) (by decide) hn hy,
    raw,add_max]

def good (Y : Cube n → ℕ) (i j : Cube n) : Bool :=
  decide (digit n (Y i) j ≤ 10000000000000) &&
  decide (high Y i j + high Y j i < bias + digit n (product 1 0 n (pulse n) i) j)

def row (Y : Cube n → ℕ) (i : Cube n) : Bool :=
  decide (Y i < size n) && allRows n (good Y i)

def check (Y : Cube n → ℕ) : Bool := allRows n (row Y)

theorem good_entry (hn : n ≤ 255) {Y : Cube n → ℕ} (hy : Compact Y) {i j : Cube n}
    (h : good Y i j = true) : valid 98 174 (decode Y) i j = true := by
  rw [good,Bool.and_eq_true] at h
  have hg := Int.ofNat_lt.mpr (of_decide_eq_true h.2)
  rw [Nat.cast_add,Nat.cast_add,high_eq hn hy,high_eq hn hy,direction_entry hn] at hg
  apply decide_eq_true
  linarith only [hg]

theorem correct (hn : n ≤ 255) {Y : Cube n → ℕ} (hy : check Y = true) :
    Cert (98/1000) (174/1000) (witness (decode Y)) := by
  rw [check,rows_iff] at hy
  have hc (i : Cube n) : Y i < size n ∧ ∀ j, good Y i j = true := by
    have hi := hy i
    rwa [row,Bool.and_eq_true,decide_eq_true_eq,rows_iff] at hi
  have hh : Compact Y := by
    refine ⟨fun i => (hc i).1,fun i j => ?_⟩
    have h := (hc i).2 j
    rw [good,Bool.and_eq_true] at h
    exact of_decide_eq_true h.1
  exact valid_cert 98 174 _ (fun i j => good_entry hn hh ((hc i).2 j))

theorem strict (hn : n ≤ 255) {Y : Cube n → ℕ} (hy : check Y = true) :
    StrictMonoOn (fun x => x * signal x n) (Icc (98/1000) (174/1000)) :=
  ConeTest.strict (by norm_num) (correct hn hy)

end
end Theory.KitaevCut.Lane
