import InsetGuardLanes

/-!
# Two encodings of each row
-/

set_option autoImplicit false
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.Inset.Machine.Guard
open Finset KitaevCheck

def Sums (n x : ℕ) (f : ℕ → ℤ) : Prop :=
  (x : ℤ) - center n = ∑ j ∈ range n, (radix:ℤ)^j * f j

structure Packed (n x y : ℕ) (f : ℕ → ℤ) : Prop where
  fwd : Sums n x f
  rev : Sums n y (fun j => f (n-1-j))
  size : ∀ j < n, |f j| < (bias:ℤ)

variable {n x y a b : ℕ} {f g : ℕ → ℤ}

theorem Packed.dot (hx : Packed n x y f) (ha : Packed n a b g)
    (hp : 0 < n) (hn : n ≤ 2048) :
    Guard.dot n x b = ∑ j ∈ range n, f j * g j := by
  have hx' := read_signed hx.fwd hx.size
  have hb' := read_signed ha.rev (fun j hj => ha.size _ (by omega))
  rw [dot_eq hp hn (fun j h => (hx' j h).2) (fun j h => (hb' j h).2)]
  apply Finset.sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  rw [(hx' j h).1,(hb' (n-1-j) (by omega)).1]
  rw [show n-1-(n-1-j)=j by omega]

theorem total_eq (f : ℕ → ℤ) (n : ℕ) :
    total f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [total]
  | succ k ih => rw [total,ih,sum_range_succ]

variable {s : Dyadic.Data} {L T : Rows} {i : ℕ}

structure Ready (s : Dyadic.Data) (n : ℕ) (L T : Rows) (i : ℕ) : Prop where
  packed : Packed n (L i) (T i) (elem (L i))
  small : ∀ j < n, |elem (L i) j| ≤ 2^25
  parity : ∀ j < n, s.odd i ≠ s.odd j → elem (L i) j = 0

theorem ready (h : baseTest s n L T i = true) : Ready s n L T i := by
  simp only [baseTest,Bool.and_eq_true,decide_eq_true_eq,every_eq,Bool.or_eq_true,
    beq_iff_eq] at h
  have hh (j : ℕ) (hj : j < n) : |elem (L i) j| ≤ 2^25 := by
    have h₁ := (h.2 j hj).1.1
    rw [← Int.natCast_natAbs]
    exact_mod_cast h₁
  refine ⟨⟨signed_expansion h.1.1,?_,?_⟩,hh,?_⟩
  · unfold Sums
    rw [signed_expansion h.1.2]
    apply Finset.sum_congr rfl
    intro j hj
    have h₀ := mem_range.mp hj
    have ht := (h.2 (n-1-j) (by omega)).1.2
    rw [show n-1-(n-1-j)=j by omega] at ht
    unfold elem
    rw [← ht]
  · exact fun j hj => lt_of_le_of_lt (hh j hj) (by decide)
  · intro j hj hne
    exact ((h.2 j hj).2).resolve_left hne

end Theory.KitaevCut.Inset.Machine.Guard
