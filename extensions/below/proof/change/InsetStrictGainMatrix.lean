import InsetStrictGainLanes
import InsetStrictStoreFirst

/-!
# Decoding the two transformed storage forms
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Machine.StrictStorage Finset
open Guard (Rows)

structure Certified (d n : ℕ) (D : Data) : Prop where
  positive : 0 < n
  enough : d ≤ n
  small : n+2 ≤ 2^11
  init : initial n D = true
  rows : ∀ i < n+2, test d n D i = true

variable {n d i j k : ℕ} {D : Data} {A S : Rows}

theorem Certified.tests (h : Certified d n D) (hi : i < n+2) :
    shortTest d n D i = true ∧ near (n+2) (2^274) (delta n D i) = true := by
  simpa only [test,Bool.and_eq_true] using h.rows i hi

theorem Certified.forms (h : Certified d n D) :
    Good n (n+2) D.A ∧ Good n (n+2) D.B ∧ Good n n D.start ∧
    Good n n D.stop ∧ Good n n D.current := by
  have hx (k : ℕ) (hk : k < n) := (h.tests (i := k) (by omega)).1
  simp only [shortTest,Bool.and_eq_true] at hx
  have h₁ (k : ℕ) (hk : k < n) := (hx k hk).1.1
  constructor
  · intro k hk
    have hz := h₁ k hk
    simp only [hk,↓reduceIte,Bool.and_eq_true] at hz
    exact hz.1.1.1.1
  simp only [Good]
  refine ⟨?_,?_,?_,?_⟩ <;> intro k hk <;> have hz := h₁ k hk <;>
    simp only [hk,↓reduceIte,Bool.and_eq_true] at hz
  · exact hz.1.1.1.2
  · exact hz.1.1.2
  · exact hz.1.2
  · exact hz.2

theorem Certified.factor (h : Certified d n D) : Good (n+2) (n+2) D.factor := by
  intro i hi
  have hx := (h.tests hi).1
  simp only [shortTest,Bool.and_eq_true] at hx
  exact hx.1.2

theorem Certified.clear (h : Certified d n D) :
    Good d d D.clear ∧ ∀ i < d, near d (2^173) (clearRow d D.current D.clear i) = true := by
  have hx (i : ℕ) (hi : i < d) : size d (D.clear i) = true ∧
      near d (2^173) (clearRow d D.current D.clear i) = true := by
    have h₁ := (h.tests (i := i) (by have := h.enough; omega)).1
    simp only [shortTest,Bool.and_eq_true,hi,↓reduceIte] at h₁
    exact h₁.2
  exact ⟨fun i hi => (hx i hi).1,fun i hi => (hx i hi).2⟩

theorem Certified.vectors (h : Certified d n D) :
    size (n+2) D.U = true ∧ size (n+2) D.out = true ∧ cell (D.start (n-1)) (n-1) < 0 := by
  have hx := h.init
  simp only [initial,Bool.and_eq_true,decide_eq_true_eq] at hx
  exact ⟨hx.1.1,hx.1.2,hx.2⟩

def times (n : ℕ) (A S : Rows) (i j : ℕ) : ℤ :=
  ∑ k ∈ range n, cell (A k) i * cell (S k) j

def form (n : ℕ) (A S : Rows) (i j : ℕ) : ℤ :=
  ∑ k ∈ range n, times n A S i k * cell (A k) j

theorem times_limit {m : ℕ} (hn : n ≤ 2^13) (ha : Good n m A) (hs : Good n n S)
    (hi : i < m) (hj : j < n) : |times n A S i j| ≤ 2^243 := by
  rw [times,show (2:ℤ)^243 = 2^13 * (2^115 * 2^115) by decide]
  apply sum_abs_limit hn (by decide)
  intro k hk
  rw [abs_mul]
  exact mul_le_mul (cell_limit (ha k hk) hi) (cell_limit (hs k hk) hj) (abs_nonneg _) (by decide)

theorem square_limit (hn : n ≤ 2^13) (ha : Good n n A)
    (hi : i < n) (hj : j < n) : |square n A i j| ≤ 2^243 :=
  times_limit hn ha ha hi hj

theorem form_limit (hn : n ≤ 2^13) (ha : Good n (n+2) A) (hs : Good n n S)
    (hi : i < n+2) (hj : j < n+2) : |form n A S i j| ≤ 2^371 := by
  rw [form,show (2:ℤ)^371 = 2^13 * (2^243 * 2^115) by decide]
  apply sum_abs_limit hn (by decide)
  intro k hk
  rw [abs_mul]
  exact mul_le_mul (times_limit hn ha hs hi hk) (cell_limit (ha k hk) hj) (abs_nonneg _) (by decide)

theorem middle_eq (hn : n ≤ 2^13) (ha : Good n (n+2) A) (hs : Good n n S)
    (hi : i < n+2) (hj : j < n) : midCell (mid n A S i) j = times n A S i j := by
  rw [midCell,mid,combine_eq hs]
  have he := take_signed (f := times n A S i) (b := 2^256) (by
    intro k hk
    have h₁ := abs_le.mp (times_limit hn ha hs hi hk)
    unfold StrictStorage.base
    omega) hj
  change (lane (biased n (2^256) (weigh n (times n A S i))) j:ℤ) - _ = _
  rw [he]
  norm_num

theorem quadratic_eq (hn : n ≤ 2^13) (ha : Good n (n+2) A) (hs : Good n n S)
    (hi : i < n+2) : quadratic n A S i = weigh (n+2) (form n A S i) := by
  rw [quadratic,combine_eq ha]
  apply congrArg (weigh _)
  funext j
  apply sum_congr rfl
  intro k hk
  rw [middle_eq hn ha hs hi (mem_range.mp hk)]

end Theory.KitaevCut.Inset.Machine.StrictGain
