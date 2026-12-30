import InsetSeedRows

/-!
# Exact series and its parity

The vectors solving the two zero-run systems do not enter the series.
Here both can be set to zero. The general model below allows arbitrary
choices so that the same series can be used in the residual proof.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Dyadic.Data
open Matrix
noncomputable section

variable (s : Data) (n : ℕ) (e : ℝ)

def column : Column (Fin n → ℝ) :=
  (dotProductBilin ℝ ℝ).flip (s.v n)

theorem column_apply (x : Fin n → ℝ) : s.column n x = x ⬝ᵥ s.v n := rfl

def raw : Model (Fin n → ℝ) where
  T t := (s.trans n t).vecMulLinear
  a := s.head n e
  b := s.column n
  p := 0
  q := 0

def W : Series := (s.raw n e).W

def parity : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (diagonal (s.sign n)).vecMulLinear

theorem parity_apply (x : Fin n → ℝ) (i : Fin n) : s.parity n x i = x i * s.sign n i :=
  by rw [parity,vecMulLinear_apply,Matrix.vecMul_diagonal]

theorem parity_start : s.parity n (s.head n e) = s.head n e := by
  ext i
  rw [parity_apply,head_sign]

theorem parity_stop (x : Fin n → ℝ) : s.column n (s.parity n x) = s.column n x := by
  simp only [column_apply, dotProduct, parity_apply, mul_assoc, out_sign]

theorem parity_transition (x : Fin n → ℝ) (t : Bool) :
    (s.parity n x) ᵥ* (s.trans n t) =
    (if t then (-1 : ℝ) else 1) • s.parity n (x ᵥ* s.trans n t) := by
  ext j
  simp only [vecMul, dotProduct, parity_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc,s.move_sign]
  ring

theorem raw_symmetry : (s.raw n e).Symmetry (s.parity n) := by
  refine ⟨s.parity_start n e,s.parity_stop n,?_,?_⟩
  · intro x
    simpa only [raw,vecMulLinear_apply,Bool.false_eq_true,ite_false,one_smul] using s.parity_transition n x false
  · intro x
    simpa only [raw,vecMulLinear_apply,ite_true,neg_one_smul] using s.parity_transition n x true

theorem even : grade (s.W n e) = s.W n e := (s.raw_symmetry n e).even

theorem empty (h : 0 < s.tally n) : s.W n e [] = e/2 := s.head_dot n e h

end
end Theory.KitaevCut.Inset.Machine.Dyadic.Data
