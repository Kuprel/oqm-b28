import GreenRowsLimit
import PackedCutZero

/-!
# Enumeration and integer arithmetic on finite indices
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenTable
open Survival UnsolvedTargets GreenRows
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

noncomputable def each (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => f i && each f i

noncomputable def isum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => isum f i + f i

theorem each_true {f : ℕ → Bool} (h : each f n = true) : ∀ i < n, f i = true := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [each,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with w|rfl
    · exact ih h.2 _ w
    · exact h.1

theorem isum_eq (f : ℕ → ℤ) (n : ℕ) : isum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [isum,Finset.sum_range_succ,ih]

def allFin (p : Fin n → Bool) : Bool :=
  each (fun i => if hi : i < n then p ⟨i,hi⟩ else false) n

def sumFin (p : Fin n → ℤ) : ℤ :=
  isum (fun i => if hi : i < n then p ⟨i,hi⟩ else 0) n

theorem allFin_true {p : Fin n → Bool} (h : allFin p = true) (i : Fin n) : p i = true := by
  simpa only [dite_eq_left i.isLt] using each_true h i i.isLt

theorem sumFin_eq (p : Fin n → ℤ) : sumFin p = ∑ i, p i := by
  rw [sumFin,isum_eq,Finset.sum_fin_eq_sum_range]

def prepend (b : Fin 2) (x : Bits n) : Bits (n+1) := Fin.cases b x

noncomputable def allBits : ∀ n, (Bits n → Bool) → Bool
  | 0, p => p (fun _ => 0)
  | n+1, p => allBits n (fun x => p (prepend 0 x) && p (prepend 1 x))

theorem allBits_true {p : Bits n → Bool} (h : allBits n p = true) (x : Bits n) :
    p x = true := by
  induction n with
  | zero =>
    rw [show x = (fun _ => 0) by funext i; exact Fin.elim0 i]
    exact h
  | succ k ih =>
    rw [allBits] at h
    let y : Bits k := fun i => x i.succ
    have w : x = prepend (x 0) y := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
    have e := ih h y
    rw [Bool.and_eq_true] at e
    rw [w]
    rcases show x 0 = 0 ∨ x 0 = 1 by omega with h0|h1
    · rw [h0]; exact e.1
    · rw [h1]; exact e.2

noncomputable def sign : ∀ n, Bits n → ℤ
  | 0, _ => 1
  | n+1, x => (if x 0 = 0 then -1 else 1) * sign n (fun i => x i.succ)

theorem sign_cast (x : Bits n) : (sign n x : ℝ) = paritySign x := by
  induction n with
  | zero => simp [sign,paritySign]
  | succ n ih =>
    rw [paritySign,Fin.prod_univ_succ,sign,Int.cast_mul,ih]
    congr 1
    unfold z
    split <;> simp

theorem sign_iff (x : Bits n) : sign n x = -1 ↔ negative x := by
  rw [negative,← sign_cast]
  exact_mod_cast Iff.rfl

end
end Theory.KitaevPauli.Ring.GreenTable
