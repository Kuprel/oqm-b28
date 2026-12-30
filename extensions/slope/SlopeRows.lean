import SlopeForm

/-!
# Positive vector tests in the odd, alternating gauge

Only odd rows are needed. A test vector may be assigned arbitrary values
on even rows. The common reference coordinate is strictly positive.
-/

set_option autoImplicit false
namespace Theory.KitaevPauli.Ring.Slope
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Green
open Qubit (σz)
open scoped Fin.CommRing ComplexOrder MatrixOrder
noncomputable section

variable {n : ℕ} {t lo hi : ℝ} {v : Vec n}

def term (t : ℝ) (v : Vec n) (x : Index n) (j : Fin (n+3)) : ℝ :=
  (if x j = 0 then 4*(1+t) else 0) * v x -
    (2*t + if x j = 0 then 4 else 0) * v (pairFlip (j+1) x)

def row (t : ℝ) (v : Vec n) (x : Index n) := ∑ j, term t v x j

def signed (v : Vec n) (x : Index n) : ℂ := ↑(gauge x * v x)

theorem signed_at (v : Vec n) (x : Index n) : ↑(gauge x) * signed v x = ↑(v x) := by
  rw [signed, ← Complex.ofReal_mul, ← mul_assoc, gauge_sq x, one_mul]

theorem term_eq (t : ℝ) (v : Vec n) {x : Index n} (hx : negative x) (j : Fin (n+3)) :
    (gauge x : ℂ) * (localOp j t *ᵥ signed v) x = ↑(term t v x j) := by
  have h := signed_at v x
  have k := (bond_action (j+1) (signed v) hx).trans (signed_at v _)
  simp only [localOp, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul, z_action]
  simp only [term, z]
  split_ifs <;> push_cast <;>
    first
    | linear_combination (4 + 4 * (t : ℂ)) * h - (4 + 2 * (t : ℂ)) * k
    | linear_combination -(2 * (t : ℂ)) * k

theorem row_eq (ht : 0 < t) (v : Vec n) {x : Index n} (hx : negative x) :
    row t v x = (op (parameter t) n *ᵥ v) x - count n * t^2 * v x := by
  have hs : (gauge x : ℂ) * (pencil n t *ᵥ signed v) x = ↑(row t v x) := by
    rw [pencil_eq n ht, sum_mulVec, Finset.sum_apply, Finset.mul_sum, row, Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun j _ => term_eq t v hx j)
  rw [pencil, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply,
    Pi.smul_apply, Pi.smul_apply, Complex.real_smul, Complex.real_smul,
    mul_sub, mul_left_comm _ (↑(count n * t^2) : ℂ), signed_at] at hs
  have hh := congrArg Complex.re hs.symm
  simp only [mulVec, dotProduct, signed, Complex.re_sum, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero] at hh
  rw [hh, op, smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [of_apply]
  ring

theorem symmetric (α : ℝ) (n : ℕ) : (op α n)ᵀ = op α n := by
  have hh : (hamiltonian (n+3) α).IsHermitian := by
    simpa only [hamiltonian, pow_two, KitaevLimit.energy] using
      (energy_psd (charge_herm (L := n+3) (by omega) α)).isHermitian
  ext x y
  have h := congrArg Complex.re (congrFun (congrFun hh.eq x) y)
  simp only [conjTranspose_apply, Complex.star_def, Complex.conj_re] at h
  simp only [op, transpose_apply, Matrix.smul_apply, of_apply, smul_eq_mul, h]
  ring

theorem dot_eq (ht : 0 < t) {u : Vec n} (hu : State (parameter t) u) (v : Vec n) :
    u ⬝ᵥ row t v = cost n t * (u ⬝ᵥ v) := by
  calc
    _ = u ⬝ᵥ (op (parameter t) n *ᵥ v - (count n*t^2) • v) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : negative x
      · rw [row_eq ht _ hx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      · rw [hu.support x hx, zero_mul, zero_mul]
    _ = _ := by
      rw [dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose, symmetric, hu.eigen,
        smul_dotProduct, dotProduct_smul, cost, value, sub_mul, smul_eq_mul, smul_eq_mul]

def Positive (v : Vec n) : Prop := ∀ x, negative x → 0 < v x

theorem dot_pos {u : Vec n} (hu : State (parameter t) u) (hv : Positive v) : 0 < u ⬝ᵥ v := by
  apply Finset.sum_pos'
  · intro x _
    by_cases hx : negative x
    · exact mul_nonneg (hu.positive _) (hv x hx).le
    · rw [hu.support x hx, zero_mul]
  exact ⟨ref n, Finset.mem_univ _, mul_pos hu.atRef (hv _ (ref_neg n))⟩

theorem test (ht : 0 < t) (hv : Positive v)
    (hl : ∀ x, negative x → lo * v x ≤ row t v x)
    (hh : ∀ x, negative x → row t v x ≤ hi * v x) :
    cost n t ∈ Icc lo hi := by
  obtain ⟨u, hu⟩ := state (parameter_mem ht) n
  have h := dot_pos hu hv
  constructor
  · apply le_of_mul_le_mul_right _ h
    rw [← dot_eq ht hu, ← smul_eq_mul, ← dotProduct_smul]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : negative x
    · exact mul_le_mul_of_nonneg_left (hl x hx) (hu.positive _)
    · rw [hu.support x hx, zero_mul, zero_mul]
  · apply le_of_mul_le_mul_right _ h
    rw [← dot_eq ht hu, ← smul_eq_mul, ← dotProduct_smul]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : negative x
    · exact mul_le_mul_of_nonneg_left (hh x hx) (hu.positive _)
    · rw [hu.support x hx, zero_mul, zero_mul]

end
end Theory.KitaevPauli.Ring.Slope
