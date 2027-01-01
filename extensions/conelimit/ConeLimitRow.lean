import ConeLimitVariance

/-!
# The exact action on the odd part of the product
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Theory.KitaevPauli.Ring.ConeLimit
open InverseCone ConeWeights ConeSquare KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}

theorem undo_sign {x : Bits N} (hx : negative x) :
    (gauge x : ℂ) * trial N x = (amp x : ℂ) := by
  rw [trial,ite_eq_left hx,Complex.ofReal_mul,← mul_assoc,← Complex.ofReal_mul,gauge_sq]
  simp

variable [NeZero N]

theorem amp_pair (hN : 2 < N) (i : Fin N) (x : Bits N) :
    amp (pairFlip i x) = factor (x (i+1)) * (factor (x i) * amp x) := by
  rw [pairFlip,amp_flip,amp_flip,flip_other (succ_ne (by omega) i)]

theorem step_action (hN : 2 < N) (a : ℝ) (i : Fin N) {x : Bits N}
    (hx : negative x) :
    (spinTerm i a *ᵥ trial N) x = (step a i x : ℂ) * trial N x := by
  have hg : (gauge x : ℂ) ≠ 0 := by
    intro h
    have e := gauge_sq x
    rw [Complex.ofReal_eq_zero.mp h] at e
    norm_num at e
  have hf : negative (pairFlip (i+1) x) := by rw [negative,parity_pair];exact hx
  apply mul_left_cancel₀ hg
  rw [mul_left_comm (gauge x : ℂ) (step a i x : ℂ),undo_sign hx]
  simp only [spinTerm,sub_mulVec,add_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,
    Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Complex.real_smul,z_action]
  have hb := bond_action (i+1) (trial N) hx
  rw [undo_sign hf,amp_pair hN] at hb
  have ht := undo_sign hx
  rw [show trial N x = (amp x : ℂ) / gauge x from (eq_div_iff hg).2
    ((mul_comm _ _).trans ht)]
  rw [show (bondReflection (i+1) *ᵥ trial N) x = _ from
    (eq_div_iff hg).2 ((mul_comm _ _).trans hb)]
  unfold step cell
  push_cast
  field_simp
  ring

theorem charge_zero (a : ℝ) (x : Bits N) (u : Bits N → ℂ)
    (h : ∀ i : Fin N, u (flip i x) = 0) : (charge N a *ᵥ u) x = 0 := by
  rw [charge_action]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [b_action,h,mul_zero,mul_zero]

theorem even_zero (a : ℝ) {x : Bits N} (hx : ¬ negative x) :
    (hamiltonian N a *ᵥ trial N) x = 0 := by
  rw [hamiltonian,pow_two,smul_mulVec,← mulVec_mulVec,Pi.smul_apply]
  have hf : (charge N a *ᵥ charge N a *ᵥ trial N) x = 0 := by
    apply charge_zero
    intro i
    apply charge_zero
    intro j
    have hh : ¬ negative (flip j (flip i x)) := by simpa [negative] using hx
    exact ite_eq_right hh
  rw [hf,smul_zero]

theorem spin_action (hN : 2 < N) (a : ℝ) (x : Bits N) :
    (hamiltonian N a *ᵥ trial N) x =
      ((∑ i, step a i x : ℝ):ℂ) * trial N x := by
  by_cases hx : negative x
  · rw [← spinSum_eq hN,spinSum,sum_mulVec,Finset.sum_apply,Complex.ofReal_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => step_action hN _ _ hx
  rw [even_zero a hx,trial,ite_eq_right hx,mul_zero]

end
end Theory.KitaevPauli.Ring.ConeLimit
