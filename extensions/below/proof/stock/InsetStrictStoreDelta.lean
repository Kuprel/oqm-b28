import InsetStrictStoreFirst

/-!
# An exact integer test for each pair of like parities
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open Finset Guard

def m (d : Source) (n i k : ℕ) := entry d (addr n i) (addr n k)
def f (d : Source) (n i : ℕ) := last d (addr n i)
def g (d : Source) (n i : ℕ) := front d (addr n i)
def t (d : Source) (n i : ℕ) := odd d.s (addr n i)
def cross (d : Source) (n : ℕ) (X : Rows) (i j : ℕ) : ℤ :=
  ∑ k ∈ range (4*n+2), product n X (entry d (addr n i)) k * m d n j k

def defect (d : Source) (n : ℕ) (X : Rows) (i j : ℕ) : ℤ :=
  cross d n X i j + f d n i * f d n j * 2^160 - coeff X i j * 2^320 +
    if i = j then shift else 0

def cost (d : Source) (n : ℕ) (X : Rows) : ℤ :=
  ∑ k ∈ range (4*n+2), product n X (front d) k * g d n k

variable {d : Source} {n i j : ℕ} {c : Table} {X : Rows}

theorem Valid.limited (h : Valid d n c) (hi : i < 4*n+2) :
    Limited n (StrictStorage.entry d (addr n i)) := fun _ hk => h.entry (inside hi) (inside hk)

theorem RowsValid.both (h : RowsValid d n c X) (hi : i < 4*n+2) :
    StrictStorage.both d n c (half n X (entry d (addr n i))) = weigh (4*n+2) (cross d n X i) := by
  rw [both_eq h.toValid]
  apply congrArg (weigh _)
  funext j
  unfold component cross
  apply sum_congr rfl
  intro k hk
  rw [h.get (h.limited hi) (mem_range.mp hk)]
  rfl

theorem RowsValid.delta (h : RowsValid d n c X) (hi : i < 4*n+2) :
    StrictStorage.delta d n c X i = weigh (4*n+2) (defect d n X i) := by
  unfold StrictStorage.delta
  dsimp only
  rw [h.both hi,h.tails.2.2.expand,h.raw hi,weigh_mono hi,
    mul_comm _ ((2:ℤ)^160),mul_comm _ ((2:ℤ)^320),
    weigh_mul,weigh_mul,weigh_mul,weigh_add,weigh_sub,weigh_add]
  apply congrArg (weigh _)
  funext j
  unfold defect f
  ring

theorem RowsValid.cross (h : RowsValid d n c X) (hi : i < 4*n+2) (hj : j < 4*n+2) :
    |StrictStorage.cross d n X i j| ≤ 2^533 := by
  rw [StrictStorage.cross,show (2:ℤ)^533 = 2^13 * (2^353 * 2^167) by decide]
  apply sum_abs_limit h.dim (by decide)
  intro k hk
  rw [abs_mul]
  exact mul_le_mul (h.bound (h.limited hi) hk) (h.limited hj k hk) (abs_nonneg _) (by decide)

theorem RowsValid.whole (h : RowsValid d n c X) (hi : i < 4*n+2) (hj : j < 4*n+2) :
    |defect d n X i j| ≤ 2^541 := by
  have hc := abs_le.mp (h.cross hi hj)
  have hf : |f d n i * f d n j| ≤ 2^167 * 2^167 := by
    rw [abs_mul]
    exact mul_le_mul (h.ends hi).2.1 (h.ends hj).2.1 (abs_nonneg _) (by decide)
  have hr := abs_le.mp hf
  have hx := abs_le.mp (h.size hi hj)
  have hs : |if i = j then shift else 0| ≤ (2:ℤ)^480 := by split <;> decide
  have ht := abs_le.mp hs
  rw [defect,abs_le]
  omega

theorem RowsValid.tight (h : RowsValid d n c X) (hi : i < 4*n+2) (hj : j < 4*n+2)
    (he : t d n i = t d n j) : |defect d n X i j| ≤ 2^370 := by
  have v := (h.tests hi).2
  rw [h.delta hi] at v
  unfold t at he
  rw [he] at v
  exact near_ok v (fun _ hk => h.whole hi hk) hj (h.mask hj)

theorem RowsValid.cost (h : RowsValid d n c X) (e : energyTest d n X = true) :
    StrictStorage.cost d n X * 10^26 ≤ 59370^2 * 2^480 := by
  have hr : Limited n (front d) := fun _ hi => (h.ends hi).1
  have eq : energy d n X = StrictStorage.cost d n X := by
    simp only [energy,total_eq,StrictStorage.cost]
    apply sum_congr rfl
    intro i hi
    rw [h.get hr (mem_range.mp hi)]
    rfl
  simpa only [energyTest,eq,decide_eq_true_eq] using e

end Theory.KitaevCut.Inset.Machine.StrictStorage
