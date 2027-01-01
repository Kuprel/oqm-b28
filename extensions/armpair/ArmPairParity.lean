import ArmPairAction

/-! The anticommutator with parity is diagonal and has only two possible entries. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmPair
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

theorem pick_onto (z : Cube (n+1)) : ∃ i x, z = pick n i x := by
  induction n with
  | zero =>
    cases z with
    | inl x => exact ⟨false,(),rfl⟩
    | inr x => exact ⟨true,(),rfl⟩
  | succ n ih =>
    cases z with
    | inl z =>
      obtain ⟨i,x,rfl⟩ := ih z
      exact ⟨i,Sum.inl x,rfl⟩
    | inr z =>
      obtain ⟨i,x,rfl⟩ := ih z
      refine ⟨!i,Sum.inr x,?_⟩
      rw [pick,Bool.not_not]

theorem part_mask (w : V (n+1)) (i : Bool) :
    part i (parity (n+1) * w) = sign i • part i w := by
  funext z
  simp only [part,Pi.mul_apply,at_pick,Pi.smul_apply,smul_eq_mul]

theorem anti (t : ℝ) (z : Cube n) :
    ∃ r, (r = t ∨ r = 2+t) ∧ ∀ u : V n,
      (arm t n *ᵥ (parity n * u)) z + parity n z * (arm t n *ᵥ u) z = 2*r*u z := by
  cases n with
  | zero =>
    refine ⟨t,Or.inl rfl,?_⟩
    intro u
    rw [arm_zero,smul_mulVec,one_mulVec,smul_mulVec,one_mulVec]
    change t*(1*u z)+1*(t*u z) = _
    ring
  | succ n =>
    obtain ⟨i,z,rfl⟩ := pick_onto z
    refine ⟨1+t-sign i * parity n z,?_,?_⟩
    · rcases signs z with h|h <;> rw [h] <;> cases i <;> simp only [sign]
      · left; ring
      · right; ring
      · right; ring
      · left; ring
    intro u
    rw [at_pick]
    change part i (arm t (n+1) *ᵥ (parity (n+1) * u)) z +
      sign i * part i (arm t (n+1) *ᵥ u) z = 2*_ * part i u z
    rw [part_arm,part_arm,part_mask,part_mask,mulVec_smul]
    cases i <;> simp only [sign,Bool.not_true,Bool.not_false,Pi.smul_apply,smul_eq_mul] <;> ring

end
end Theory.KitaevCut.ArmPair
