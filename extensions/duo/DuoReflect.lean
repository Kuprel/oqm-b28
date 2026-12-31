import DuoSkew

/-!
# Anticommutation with the reflected character
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Duo
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

def twistWeight (x y : Bits N) : ℝ :=
  if paritySign x = paritySign y then
    gauge x * gauge y * character x y *
      ∑ i : Fin N, -(leftSign x (i.val+1) * rightSign y i.val)
  else 0

theorem twist_swap (x y : Bits N) : twistWeight x y = twistWeight y x := by
  unfold twistWeight
  by_cases h : paritySign x = paritySign y
  · rw [ite_eq_left h, ite_eq_left h.symm,character_swap x,mul_comm (gauge x)]
    congr 1
    refine Fintype.sum_equiv Fin.revPerm _ _ ?_
    intro i
    change _ = -(leftSign y (i.rev.val+1) * rightSign x i.rev.val)
    rw [complement x (i.val+1) (by omega),complement y (i.rev.val+1) (by omega), h,
      Fin.val_rev,show N-(i.val+1)+1 = N-i.val by omega,Nat.sub_sub_self i.isLt.le]
    ring
  rw [ite_eq_right h,ite_eq_right (Ne.symm h)]

theorem twist_entry (x y : Bits N) :
    (skew N * dual N) x y = (twistWeight x y : ℂ) := by
  change (skew N *ᵥ fun u => dual N u y) x = _
  rw [skew_action]
  simp_rw [b_action,dual_entry]
  unfold twistWeight
  by_cases h : paritySign x = paritySign y
  · rw [ite_eq_left h, Finset.mul_sum]
    have aux (i : Fin N) :
        z (x i) * ((∏ a ∈ Finset.Iio i, z (x a)) * realEntry (flip i x) y) =
        gauge x * gauge y * character x y *
          -(leftSign x (i.val+1) * rightSign y i.val) := by
      have hne : paritySign (flip i x) ≠ paritySign y := by
        rw [parity_flip,h]
        rcases sign_cases y with e | e <;> norm_num [e]
      rw [realEntry,ite_eq_right hne,character_flip,left_step,
        ← mul_assoc _ (gauge (flip i x) * gauge y),← mul_assoc _ (gauge (flip i x)),string_gauge]
      ring
    exact_mod_cast Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => aux i)
  rw [ite_eq_right h,Complex.ofReal_zero]
  apply Finset.sum_eq_zero
  intro i _
  have he : paritySign (flip i x) = paritySign y := by
    rw [parity_flip]
    rcases sign_cases x with a|a <;> rcases sign_cases y with d|d <;> simp_all
  simp [realEntry,he]

theorem twist_anti (N : ℕ) [NeZero N] :
    dual N * skew N = -(skew N * dual N) := by
  have h : (skew N * dual N)ᴴ = skew N * dual N := by
    ext x y
    rw [conjTranspose_apply,twist_entry,twist_entry,Complex.star_def,Complex.conj_ofReal,twist_swap]
  rw [conjTranspose_mul,dual_star,skew_star,mul_neg] at h
  rw [← h,neg_neg]

end
end Theory.KitaevPauli.Ring.Duo
