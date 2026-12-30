import InsetStrictStoreColumns

/-!
# Splitting the five blocks
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open Finset

def Inside (n : ℕ) : Address → Prop
  | .A i | .B i | .C i | .F i => i < n
  | .Y | .X => True

variable {n i j : ℕ} {d : Source} {c : Table}

theorem inside (hi : i < 4*n+2) : Inside n (addr n i) := by
  unfold addr
  split_ifs <;> simp only [Inside] <;> omega

@[simp] theorem indexA (hi : i < n) : addr n i = .A i := by rw [addr,ite_eq_left hi]

@[simp] theorem indexB (hi : i < n) : addr n (n+i) = .B i := by
  unfold addr
  rw [ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

@[simp] theorem indexC (hi : i < n) : addr n (2*n+i) = .C i := by
  unfold addr
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

@[simp] theorem indexY (n : ℕ) : addr n (3*n) = .Y := by
  unfold addr
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl]

@[simp] theorem indexX (n : ℕ) : addr n (3*n+1) = .X := by
  unfold addr
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl]

@[simp] theorem indexF (_hi : i < n) : addr n (3*n+2+i) = .F i := by
  unfold addr
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem Valid.entry (h : Valid d n c) {a b : Address} (ha : Inside n a) (hb : Inside n b) :
    |StrictStorage.entry d a b| ≤ 2^167 := by
  cases a <;> cases b <;> simp only [StrictStorage.entry,Inside,abs_zero,show (0:ℤ) ≤ 2^167 by decide] at ha hb ⊢
  · exact (h.columns hb).1.bound ha
  · exact (h.columns hb).2.1.bound ha
  · exact (h.columns hb).2.2.1.bound ha
  · exact (h.columns hb).2.2.1.bound ha
  · exact h.tails.1.bound ha
  · exact h.tails.2.1.bound ha
  · exact (h.columns hb).2.2.2.1.bound ha
  · exact (h.columns hb).2.2.2.2
  · exact (h.columns hb).2.2.2.2
  · exact (h.columns hb).2.2.1.bound ha

theorem blocks {V : Type} [AddCommMonoid V] (n : ℕ) (f : ℕ → V) :
    ∑ i ∈ range (4*n+2), f i =
    (∑ i ∈ range n, f i) + (∑ i ∈ range n, f (n+i)) +
    (∑ i ∈ range n, f (2*n+i)) + f (3*n) + f (3*n+1) +
    (∑ i ∈ range n, f (3*n+2+i)) := by
  rw [show 4*n+2=3*n+2+n by omega, sum_range_add, sum_range_succ, sum_range_succ,
    show 3*n=2*n+n by omega,sum_range_add,show 2*n=n+n by omega,sum_range_add]

theorem parts {V : Type} [AddCommMonoid V] (n : ℕ) (f : ℕ → Address → V) :
    ∑ i ∈ range (4*n+2), f i (addr n i) =
    (∑ i ∈ range n, f i (.A i)) + (∑ i ∈ range n, f (n+i) (.B i)) +
    (∑ i ∈ range n, f (2*n+i) (.C i)) + f (3*n) .Y + f (3*n+1) .X +
    (∑ i ∈ range n, f (3*n+2+i) (.F i)) := by
  rw [blocks,indexY,indexX]
  congr 1
  · congr 1
    congr 1
    congr 1
    · congr 1
      · exact sum_congr rfl fun i h => by rw [indexA (mem_range.mp h)]
      · exact sum_congr rfl fun i h => by rw [indexB (mem_range.mp h)]
    · exact sum_congr rfl fun i h => by rw [indexC (mem_range.mp h)]
  · exact sum_congr rfl fun i h => by rw [indexF (mem_range.mp h)]

end Theory.KitaevCut.Inset.Machine.StrictStorage
