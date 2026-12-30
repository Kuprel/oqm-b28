import RingComparison

/-!
# A comparison using the inverse of the scaled Hamiltonian

Restrict to odd occupation in the alternating gauge. The ground vector
can be chosen nonnegative with a positive coordinate at the reference
singleton. This fixes a common coordinate at all parameters.
-/

set_option autoImplicit false
namespace Theory.KitaevPauli.Ring.Green
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {n : ℕ} {α β : ℝ}

abbrev Index (n : ℕ) := Bits (n+3)
abbrev Mat (n : ℕ) := Matrix (Index n) (Index n) ℝ
abbrev Vec (n : ℕ) := Index n → ℝ

def scaled (α : ℝ) (n : ℕ) : ℝ := (2/α^2) * ringE α n

def op (α : ℝ) (n : ℕ) : Mat n := (2/α^2) •
  Matrix.of (fun x y => gauge x * (hamiltonian (n+3) α x y).re * gauge y)

def Supported (u : Vec n) : Prop := ∀ x, ¬negative x → u x = 0

structure State (α : ℝ) (u : Vec n) : Prop where
  support : Supported u
  positive : ∀ x, 0 ≤ u x
  atRef : 0 < u (ref n)
  eigen : op α n *ᵥ u = scaled α n • u

theorem scaled_pos (hα : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    0 < scaled α n :=
  mul_pos (by have := hα.1; positivity)
    (energy_pos (by omega) hα (ring_ground α n))

theorem real_action {u : Vec n} {v : Index n → ℂ}
    (hw : ∀ x, v x = ↑(gauge x * u x))
    (he : v ∈ eigenspace (n+3) α (ringE α n)) :
    op α n *ᵥ u = scaled α n • u := by
  rw [eigenspace, Module.End.mem_eigenspace_iff] at he
  change hamiltonian (n+3) α *ᵥ v = (ringE α n : ℂ) • v at he
  funext x
  have h := congrArg Complex.re (congrFun he x)
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hw, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
  rw [op, smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, scaled, mul_assoc]
  congr 1
  calc
    _ = gauge x * ∑ y, (hamiltonian (n+3) α x y).re * (gauge y * u y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      simp only [of_apply]
      ring
    _ = _ := by rw [h]; linear_combination (ringE α n * u x) * gauge_sq x

theorem state (hα : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) : ∃ u : Vec n, State α u := by
  obtain ⟨v,hv,hx⟩ := exists_at (by omega) hα (ring_ground α n) (ref_neg n)
  let w := SignRule.modulus negative gauge v
  have hw : w ∈ eigenspace (n+3) α (ringE α n) := mem_iff.mpr
    ((ringRule (Ioo_subset_Ioc_self hα) (by omega) _).modulus_kernel
      (ring_ground α n).1 (mem_iff.mp hv))
  let u : Vec n := fun i => if negative i then ‖v i‖ else 0
  refine ⟨u,fun i hi => by simp [u,hi],fun i => ?_,?_,real_action ?_ hw⟩
  · unfold u
    split <;> simp
  · unfold u
    rw [ite_eq_left (ref_neg n)]
    exact norm_pos_iff.mpr hx
  · intro i
    unfold w SignRule.modulus u
    split_ifs <;> simp

theorem overlap {u v : Vec n} (hu : State α u) (hv : State β v) : 0 < u ⬝ᵥ v := by
  apply Finset.sum_pos'
  · exact fun x _ => mul_nonneg (hu.positive x) (hv.positive x)
  exact ⟨ref n, Finset.mem_univ _, mul_pos hu.atRef hv.atRef⟩

end
end Theory.KitaevPauli.Ring.Green
