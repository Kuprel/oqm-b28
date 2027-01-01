import TiltFieldBlock

/-!
# Signs and a strict positive vector for the field coefficient
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.TiltField
open Matrix Filter Set Join KitaevLimit OneField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

theorem nonpositive (t : ℝ) (h : i < n) : Neg (slopeAt t n i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [base]
      rintro (x|x) (y|y) hxy
      · have e : x ≠ y := fun c => hxy (by rw [c])
        simp [Matrix.one_apply_ne e]
      · exact le_rfl
      · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2 : ℝ) ≤ 0)
          ((site zero_lt_one n).tpos x y)
      · have e : x ≠ y := fun c => hxy (by rw [c])
        simp [Matrix.one_apply_ne e]
    | succ i =>
      have l := Nat.lt_of_succ_lt_succ h
      rw [layer t l]
      rintro (x|x) (y|y) hxy
      · exact ih l x y fun c => hxy (by rw [c])
      · exact le_rfl
      · exact le_rfl
      · have e : x ≠ y := fun c => hxy (by rw [c])
        simpa only [fromBlocks_apply₂₂,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne e,
          smul_zero,add_zero] using ih l x y e

theorem flip_one (n : ℕ) : T n *ᵥ (fun _ => (1:ℝ)) = fun _ => 1 := by
  cases n with
  | zero => simp [T]
  | succ n =>
    have h : (fromBlocks 0 1 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) *ᵥ
        (fun _ => (1:ℝ)) = fun _ => 1 := by
      rw [fromBlocks_mulVec]
      funext x
      cases x <;> simp
    exact h

theorem weight (ht : 0 < t) (h : i < n) :
    ∃ w : Cube n → ℝ, (∀ x, 0 < w x) ∧ ∀ x, 0 < (slopeAt t n i *ᵥ w) x := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      let w : Cube n ⊕ Cube n → ℝ := Sum.elim (fun _ => 1) (fun _ => 3/t)
      have z : ∀ x, 0 < ((fromBlocks (t • 1) 0 ((-2:ℝ) • T n) (t • 1) :
          Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) *ᵥ w) x := by
        rw [fromBlocks_mulVec]
        simp only [w,Sum.elim_comp_inl,Sum.elim_comp_inr,smul_mulVec,one_mulVec,
          zero_mulVec,add_zero,flip_one]
        rintro (x|x)
        · exact mul_pos ht zero_lt_one
        · change 0 < (-2 : ℝ)*1 + t*(3/t)
          rw [mul_div_cancel₀ _ ht.ne']
          norm_num
      rw [base]
      exact ⟨w,fun x => by cases x <;> simp [w,ht],z⟩
    | succ i =>
      have l := Nat.lt_of_succ_lt_succ h
      obtain ⟨v,hp,hq⟩ := ih l
      let w := Sum.elim v v
      have z : ∀ x, 0 < ((fromBlocks (slopeAt t n i) 0 0 (slopeAt t n i +
          (if i = 0 then (2 : ℝ) else 0) • 1) :
          Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) *ᵥ w) x := by
        rw [fromBlocks_mulVec]
        simp only [w,Sum.elim_comp_inl,Sum.elim_comp_inr,zero_mulVec,zero_add,add_zero,
          add_mulVec,smul_mulVec,one_mulVec]
        rintro (x|x)
        · exact hq x
        · have a : 0 ≤ (if i = 0 then (2:ℝ) else 0) := by split <;> norm_num
          exact add_pos_of_pos_of_nonneg (hq x) (mul_nonneg a (hp x).le)
      rw [layer t l]
      exact ⟨w,fun x => by cases x <;> exact hp _,z⟩

end
end Theory.KitaevCut.TiltField
