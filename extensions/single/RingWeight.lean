import RingCommutation

/-!
# Exact energy from the relative weight of single occupations

The weights are absolute amplitudes. In particular no square is taken
until after forming the ratio of the two sums.
-/

set_option autoImplicit false

namespace Theory.KitaevPauli.Ring.Single
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {N : ℕ}

variable [NeZero N] {α E : ℝ} {u : Bits N → ℂ}

omit [NeZero N] in
def oddMass (u : Bits N → ℂ) : ℝ := ∑ y, if negative y then ‖u y‖ else 0

omit [NeZero N] in
def singleMass (u : Bits N → ℂ) : ℝ := ∑ i, ‖u (flip i (fun _ => 1))‖

omit [NeZero N] in
theorem mass_pos {x : Bits N} (hx : negative x) (hu : u x ≠ 0) : 0 < oddMass u := by
  unfold oddMass
  apply Finset.sum_pos'
  · intros; split <;> positivity
  exact ⟨x,Finset.mem_univ _,by rw [ite_eq_left hx]; exact norm_pos_iff.mpr hu⟩

omit [NeZero N] in
theorem dual_vacuum (u : Bits N → ℂ) :
    (dual N *ᵥ SignRule.modulus negative gauge u) (fun _ => 1) = (oddMass u : ℂ) := by
  rw [oddMass, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : negative i
  · have ne : (1 : ℝ) ≠ paritySign i := by rw [show paritySign i = -1 from h]; norm_num
    dsimp only
    rw [SignRule.modulus, ite_eq_left h, ite_eq_left h, dual_entry, realEntry,
        parity_vacuum, ite_eq_right ne, gauge_vacuum, one_mul, character_vacuum, mul_one,
        ← Complex.ofReal_mul, ← mul_assoc, gauge_sq, one_mul]
  simp [SignRule.modulus, h]

theorem charge_vacuum (α : ℝ) (u : Bits N → ℂ) :
    (charge N α *ᵥ SignRule.modulus negative gauge u) (fun _ => 1) =
      ((1-2*α) * singleMass u : ℝ) := by
  have h (i : Fin N) : negative (flip i (fun _ => 1)) := by
    rw [negative, parity_flip, parity_vacuum]
  rw [charge_action, singleMass, Finset.mul_sum, Complex.ofReal_sum]
  refine Fintype.sum_equiv (Equiv.addRight (1:Fin N)) _ _ ?_
  intro i
  simp only [Equiv.coe_addRight, b_action, SignRule.modulus, ite_eq_left (h _),
    ← Complex.ofReal_prod, ← Complex.ofReal_mul]
  have e (j : Fin N) : leftSign (fun _ : Fin N => 1) j.val = 1 := by
    simp [leftSign,z]
  rw [← mul_assoc ((∏ a ∈ Finset.Iio (i+1), z ((fun _ : Fin N => 1) a)) : ℝ)]
  rw [string_gauge, e, gauge_vacuum]
  norm_num [z]
  left
  ring

theorem dual_eigen (hN : 2 < N) (hu : u ∈ eigenspace N α E) :
    dual N *ᵥ u ∈ eigenspace N α E := by
  rw [eigenspace, Module.End.mem_eigenspace_iff] at hu ⊢
  change hamiltonian N α *ᵥ u = (E:ℂ) • u at hu
  change hamiltonian N α *ᵥ (dual N *ᵥ u) = (E:ℂ) • (dual N *ᵥ u)
  have e : hamiltonian N α * dual N = dual N * hamiltonian N α := by
    rw [hamiltonian, pow_two, smul_mul_assoc, mul_smul_comm, mul_assoc,
        commutes hN, ← mul_assoc, commutes hN, mul_assoc]
  rw [mulVec_mulVec, e, ← mulVec_mulVec, hu, mulVec_smul]

private theorem scalar (hN : 2 < N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2))
    (hE : ground N α E) {x : Bits N} (hx : negative x)
    (hu : u ∈ eigenspace N α E) (hne : u x ≠ 0)
    (hs : ∀ y, ¬negative y → u y = 0) :
    ∃ c : ℂ, charge N α *ᵥ u = c • (dual N *ᵥ u) := by
  let v := dual N *ᵥ (charge N α *ᵥ u)
  have hv : v ∈ eigenspace N α E := dual_eigen hN (charge_mem hu)
  have hv0 (y : Bits N) (hy : ¬negative y) : v y = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : negative j
    · have eq : (charge N α *ᵥ u) j = 0 := by
        apply charge_zero
        intro k hk
        exact hs k (fun h => hk (propext (iff_of_true h hj)))
      rw [eq,mul_zero]
    have pos (w : Bits N) (hw : ¬negative w) : paritySign w = 1 := (sign_cases w).resolve_right hw
    simp [dual_entry, realEntry, pos y hy, pos j hj]
  let d := v x / u x
  have hdiff : v - d • u = 0 := by
    apply determined hN hα hE hx ((eigenspace N α E).sub_mem hv ((eigenspace N α E).smul_mem d hu))
    · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, show d = v x / u x from rfl,
          div_mul_cancel₀ _ hne, sub_self]
    apply charge_zero
    intro y hy
    have yn : ¬ negative y := fun h => hy (propext (iff_of_true h hx))
    simp [hv0 y yn,hs y yn]
  have e := congrArg (fun w => dual N *ᵥ w) (sub_eq_zero.mp hdiff)
  change dual N *ᵥ (dual N *ᵥ (charge N α *ᵥ u)) = dual N *ᵥ (d • u) at e
  rw [mulVec_mulVec, dual_square, smul_mulVec, one_mulVec, mulVec_smul] at e
  refine ⟨((2:ℂ)^(N-1))⁻¹ * d, ?_⟩
  rw [mul_smul, ← e, inv_smul_smul₀ (by positivity)]

theorem energy_by_mass (hN : 2 < N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2))
    (hE : ground N α E) {x : Bits N} (hx : negative x)
    (hu : u ∈ eigenspace N α E) (hne : u x ≠ 0) :
    2*E = (2:ℝ)^(N-1) * ((1-2*α) * singleMass u / oddMass u)^2 := by
  let w := SignRule.modulus negative gauge u
  have hw : w ∈ eigenspace N α E :=
    mem_iff.mpr ((ringRule (Set.Ioo_subset_Ioc_self hα) hN E).modulus_kernel hE.1 (mem_iff.mp hu))
  have wx : w x ≠ 0 := by
    have hg : gauge x ≠ 0 := by
      intro a
      have := gauge_sq x
      simp [a] at this
    simp [w, SignRule.modulus,hx,hg,hne]
  obtain ⟨c,hc⟩ := scalar hN hα hE hx hw wx (fun y hy => by simp [w,SignRule.modulus,hy])
  have hc0 := congrFun hc (fun _ => 1)
  unfold w at hc0
  rw [charge_vacuum, Pi.smul_apply, smul_eq_mul, dual_vacuum] at hc0
  have hm : (oddMass u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos hx hne).ne'
  have he := charge_square hw
  rw [hc, mulVec_smul, mulVec_mulVec, commutes hN, ← mulVec_mulVec, hc, mulVec_smul,
      mulVec_mulVec, dual_square, smul_mulVec, one_mulVec] at he
  have hh := congrFun he x
  simp only [Pi.smul_apply, smul_eq_mul] at hh
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
      Complex.ofReal_div, hc0, mul_div_cancel_right₀ _ hm]
  push_cast
  apply mul_right_cancel₀ wx
  rw [← hh]
  ring

end
end Theory.KitaevPauli.Ring.Single
