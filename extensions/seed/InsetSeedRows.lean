import InsetDefectSeed

/-!
# Dyadic row data for the starting series

All entries have the same denominator. The low bit of the sign code
belongs to state zero. A zero bit indicates the even sector.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Dyadic
open Matrix Finset

structure Data where
  neg : ℕ
  initial : ℕ
  terminal : ℕ
  rows : ℕ → ℕ

def digit (x i : ℕ) : ℤ :=
  (((x >>> (96*i)) % 79228162514264337593543950336 : ℕ) : ℤ) -
    39614081257132168796771975168

namespace Data

variable (s : Data)

def odd (i : ℕ) : Bool := (s.neg >>> i) % 2 == 1

def selected (x i : ℕ) : ℤ := if s.odd i then 0 else digit x i

def pair (i : ℕ) := s.selected s.initial i * s.selected s.terminal i

def tally : ℕ → ℤ
  | 0 => 0
  | n+1 => tally n + s.pair n

theorem tally_eq (n : ℕ) : s.tally n = ∑ i ∈ range n, s.pair i := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,sum_range_succ]

noncomputable section

variable (n : ℕ)

def u (i : Fin n) : ℝ := (s.selected s.initial i : ℝ) / 2^84

def v (i : Fin n) : ℝ := (s.selected s.terminal i : ℝ) / 2^84

def sign (i : Fin n) : ℝ := if s.odd i then -1 else 1

def trans (t : Bool) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
  if (s.odd i ^^ s.odd j) = t then (digit (s.rows i) j : ℝ) / 2^84 else 0

theorem dot_eq : s.u n ⬝ᵥ s.v n = (s.tally n : ℝ) / 2^168 := by
  rw [s.tally_eq,← Fin.sum_univ_eq_sum_range]
  simp only [dotProduct, Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [u,v,pair,Int.cast_mul,div_mul_div_comm,← pow_add]

theorem positive (hp : 0 < s.tally n) : 0 < s.u n ⬝ᵥ s.v n := by
  rw [dot_eq]
  positivity

def head (e : ℝ) : Fin n → ℝ := (e / (2 * (s.u n ⬝ᵥ s.v n))) • s.u n

theorem head_dot (e : ℝ) (hp : 0 < s.tally n) : s.head n e ⬝ᵥ s.v n = e/2 := by
  have hz := (s.positive n hp).ne'
  rw [head, smul_dotProduct, smul_eq_mul]
  field_simp

theorem head_sign (e : ℝ) (i : Fin n) : s.head n e i * s.sign n i = s.head n e i := by
  unfold head
  rw [Pi.smul_apply, smul_eq_mul]
  cases h : s.odd i <;> simp [sign, u, selected, h]

theorem out_sign (i : Fin n) : s.sign n i * s.v n i = s.v n i := by
  cases h : s.odd i <;> simp [sign, v, selected, h]

theorem move_sign (t : Bool) (i j : Fin n) :
    s.sign n i * s.trans n t i j =
      (if t then (-1 : ℝ) else 1) * (s.trans n t i j * s.sign n j) := by
  cases t <;> cases a : s.odd i <;> cases b : s.odd j <;>
    simp [sign,trans,a,b]

end
end Data
end Theory.KitaevCut.Inset.Machine.Dyadic
